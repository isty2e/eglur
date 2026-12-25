use super::*;

mod results;
mod search;
use results::{BranchResults, MatchResults};
pub(super) use search::ArmSearch;
pub(super) use search::Coverage;
pub(super) use search::MatchDomain;
pub(super) use search::ResidualBranch;

#[cfg(test)]
mod poison_tests;

pub(super) enum BranchPlan {
    Complete(Outcome<TypedExpression>),
    Expression {
        expression: ExprId,
        request: TypeRequest,
        continuation: BranchContinuation,
        path: NormalContinuation,
    },
    IfBranch {
        region: ControlRegionKey,
        path: NormalContinuation,
        expression: ExprId,
        request: TypeRequest,
        frame: Box<IfFrame>,
    },
    MatchArm {
        region: ControlRegionKey,
        path: NormalContinuation,
        frame: Box<MatchFrame>,
    },
    MatchBody {
        region: ControlRegionKey,
        path: NormalContinuation,
        expression: ExprId,
        request: TypeRequest,
        frame: Box<MatchFrame>,
    },
    CompleteMatchArm(Box<MatchFrame>),
}

pub(super) enum BranchContinuation {
    EmptyMatch(OriginId),
    IfCondition {
        owner: ExpressionKey,
        origin: OriginId,
        expression: eglur_hir::IfExpr,
        request: TypeRequest,
    },
    IfBranch(Box<IfFrame>),
    MatchScrutinee {
        owner: ExpressionKey,
        expression: eglur_hir::MatchExpr,
        request: TypeRequest,
    },
    MatchGuard {
        frame: Box<MatchFrame>,
        bool_ty: TypeId,
    },
    MatchValue {
        frame: Box<MatchFrame>,
        guard_continuation: NormalContinuation,
    },
}

pub(super) struct IfFrame {
    owner: ExpressionKey,
    origin: OriginId,
    expression: eglur_hir::IfExpr,
    request: TypeRequest,
    next_branch: usize,
    condition_continuation: NormalContinuation,
    results: BranchResults,
    any_normal_branch: bool,
    poison: Option<Poison>,
    unperformed: bool,
    deferred: bool,
}

impl IfFrame {
    fn next_branch(&mut self) -> Option<(IfBranch, ExprId)> {
        let branches = [
            (IfBranch::Then, Some(self.expression.then_branch)),
            (IfBranch::Else, self.expression.else_branch),
            (IfBranch::Unknown, self.expression.unknown_branch),
        ];
        while let Some(&(slot, expression)) = branches.get(self.next_branch) {
            self.next_branch += 1;
            if let Some(expression) = expression {
                return Some((slot, expression));
            }
        }
        None
    }
}

pub(super) struct MatchFrame {
    owner: ExpressionKey,
    expression: eglur_hir::MatchExpr,
    request: TypeRequest,
    next_arm: usize,
    scrutinee_type: Option<TypeId>,
    scrutinee_continuation: NormalContinuation,
    results: MatchResults,
    strings: MatchStrings,
    search: Option<ArmSearch>,
    tuple_columns: search::TupleColumns,
    partition: Option<search::MatchPartition>,
    entries: Vec<MatchArmControl>,
    poison: PendingPoison,
    unperformed: bool,
    deferred: bool,
}

impl MatchFrame {
    fn region(&self) -> ControlRegionKey {
        ControlRegionKey::MatchArm {
            owner: self.owner,
            arm: self.next_arm,
        }
    }

    fn body_plan(self: Box<Self>, path: NormalContinuation) -> BranchPlan {
        let outer = self.request.expected_type();
        let request = if self.results.disputed_context(outer) {
            self.request.disputed_child()
        } else {
            self.request
                .definitive_child(self.results.prefix().or(outer))
        };
        BranchPlan::MatchBody {
            region: self.region(),
            path,
            expression: self.expression.arms[self.next_arm].value,
            request,
            frame: self,
        }
    }

    fn finish_patterns(
        &mut self,
        refinement: search::TupleRefinement,
    ) -> Option<search::CheckedMatchPatterns> {
        let search = self.search.take()?;
        if let Some(partition) = self.partition.take() {
            partition.finish(search.head_count(), &mut self.entries);
        }
        let missing = search.missing_entry_proof();
        let mut checked = search.finish(refinement)?;
        if self.results.has_alternative() && matches!(checked.coverage, Coverage::Exhaustive) {
            checked.coverage = Coverage::Unknown(missing);
        }
        Some(checked)
    }
}

impl<'input, 'hir, 'support> BodyChecker<'input, 'hir, 'support> {
    pub(super) fn prepare_if(
        &mut self,
        source: &SemanticSource<'_>,
        owner: ExpressionKey,
        origin: OriginId,
        expression: eglur_hir::IfExpr,
        request: TypeRequest,
    ) -> BranchPlan {
        if !self.recorder.require(
            CompileCapability::Typecheck(TypecheckCapability::CheckBranching),
            SemanticLocation::origin(source.file(), origin),
        ) {
            return BranchPlan::Complete(Outcome::Unperformed);
        }
        BranchPlan::Expression {
            path: NormalContinuation::Present,
            expression: expression.condition,
            request: TypeRequest::definitive(None),
            continuation: BranchContinuation::IfCondition {
                owner,
                origin,
                expression,
                request,
            },
        }
    }

    pub(super) fn prepare_match(
        &mut self,
        source: &SemanticSource<'_>,
        owner: ExpressionKey,
        origin: OriginId,
        expression: eglur_hir::MatchExpr,
        request: TypeRequest,
    ) -> BranchPlan {
        let capability = if expression.arms.is_empty() {
            TypecheckCapability::AnalyzeInhabitance
        } else {
            TypecheckCapability::CheckBranching
        };
        if !self.recorder.require(
            CompileCapability::Typecheck(capability),
            SemanticLocation::origin(source.file(), origin),
        ) {
            return BranchPlan::Complete(Outcome::Unperformed);
        }
        BranchPlan::Expression {
            path: NormalContinuation::Present,
            expression: expression.scrutinee,
            request: TypeRequest::definitive(None),
            continuation: if expression.arms.is_empty() {
                BranchContinuation::EmptyMatch(origin)
            } else {
                BranchContinuation::MatchScrutinee {
                    owner,
                    expression,
                    request,
                }
            },
        }
    }

    pub(super) fn resume_branch(
        &mut self,
        context: BodyContext<'_, '_>,
        continuation: BranchContinuation,
        outcome: Outcome<TypedExpression>,
    ) -> Result<BranchPlan, BodyFlow> {
        match continuation {
            BranchContinuation::EmptyMatch(origin) => {
                self.finish_empty_match(context.source, origin, outcome)
            }
            BranchContinuation::IfCondition {
                owner,
                origin,
                expression,
                request,
            } => self.resume_if_condition(
                context.source,
                owner,
                origin,
                expression,
                request,
                outcome,
            ),
            BranchContinuation::IfBranch(frame) => {
                self.resume_if_branch(context.source, frame, outcome)
            }
            BranchContinuation::MatchScrutinee {
                owner,
                expression,
                request,
            } => self.resume_match_scrutinee(context.source, owner, expression, request, outcome),
            BranchContinuation::MatchGuard { frame, bool_ty } => {
                self.resume_match_guard(context.source, frame, bool_ty, outcome)
            }
            BranchContinuation::MatchValue {
                frame,
                guard_continuation,
            } => self.resume_match_value(context.source, frame, guard_continuation, outcome),
        }
    }

    fn finish_empty_match(
        &mut self,
        source: &SemanticSource<'_>,
        origin: OriginId,
        outcome: Outcome<TypedExpression>,
    ) -> Result<BranchPlan, BodyFlow> {
        let Outcome::Known(scrutinee) = outcome else {
            return Ok(BranchPlan::Complete(outcome));
        };
        let outcome = match self.inhabitance.classify(self.signatures, scrutinee.ty)? {
            Inhabitance::Uninhabited => {
                Outcome::Known(self.value_expression(self.signatures.types().never()))
            }
            Inhabitance::Unknown | Inhabitance::Inhabited => Outcome::Poisoned(self.type_error(
                source,
                origin,
                "MATCH_NON_EXHAUSTIVE",
                "match is non-exhaustive for a possibly inhabited scrutinee",
                BTreeMap::new(),
            )?),
        };
        Ok(BranchPlan::Complete(outcome))
    }

    fn resume_if_condition(
        &mut self,
        source: &SemanticSource<'_>,
        owner: ExpressionKey,
        origin: OriginId,
        expression: eglur_hir::IfExpr,
        request: TypeRequest,
        condition: Outcome<TypedExpression>,
    ) -> Result<BranchPlan, BodyFlow> {
        let mut frame = Box::new(IfFrame {
            owner,
            origin,
            any_normal_branch: expression.else_branch.is_none(),
            expression,
            request,
            next_branch: 0,
            condition_continuation: NormalContinuation::Absent,
            results: BranchResults::Empty,
            poison: None,
            unperformed: false,
            deferred: false,
        });
        match condition {
            Outcome::Known(condition) => {
                let bool_ty = self.primitive(PrimitiveType::Bool)?;
                if condition.ty != bool_ty {
                    let found = self.type_error(
                        source,
                        self.expression_origin(source, frame.expression.condition)?,
                        "IF_CONDITION_NOT_BOOL",
                        "if condition must have type Bool or Tri",
                        BTreeMap::new(),
                    )?;
                    self.merge_poison(&mut frame.poison, &found)?;
                } else if frame.expression.unknown_branch.is_some() {
                    let found = self.type_error(
                        source,
                        origin,
                        "IF_BOOL_UNKNOWN_BRANCH_FOR_BOOL",
                        "if Bool condition has a forbidden unknown branch",
                        BTreeMap::new(),
                    )?;
                    self.merge_poison(&mut frame.poison, &found)?;
                }
                frame.condition_continuation = condition.normal_continuation;
            }
            Outcome::Poisoned(found) => self.merge_poison(&mut frame.poison, &found)?,
            Outcome::Unperformed | Outcome::NotApplicable => frame.unperformed = true,
            Outcome::Deferred => frame.deferred = true,
        }
        if frame.expression.else_branch.is_none() && frame.request.value_required {
            let found = self.type_error(
                source,
                origin,
                "IF_MISSING_ELSE_VALUE",
                "if without else cannot be used as a value",
                BTreeMap::new(),
            )?;
            self.merge_poison(&mut frame.poison, &found)?;
        }
        self.advance_if(frame)
    }

    fn advance_if(&mut self, mut frame: Box<IfFrame>) -> Result<BranchPlan, BodyFlow> {
        if let Some((branch, expression)) = frame.next_branch() {
            return Ok(BranchPlan::IfBranch {
                region: ControlRegionKey::IfBranch {
                    owner: frame.owner,
                    branch,
                },
                path: frame.condition_continuation,
                expression,
                request: frame
                    .request
                    .definitive_child(frame.results.prefix().or(frame.request.expected_type())),
                frame,
            });
        }
        if let Some(poison) = frame.poison {
            return Ok(BranchPlan::Complete(Outcome::Poisoned(poison)));
        }
        if frame.unperformed {
            return Ok(BranchPlan::Complete(Outcome::Unperformed));
        }
        if frame.deferred {
            return Ok(BranchPlan::Complete(Outcome::Deferred));
        }
        let ty = if frame.expression.else_branch.is_none() {
            self.primitive(PrimitiveType::Unit)?
        } else {
            frame
                .results
                .prefix()
                .unwrap_or_else(|| self.signatures.types().never())
        };
        let branch_continuation = if frame.any_normal_branch {
            NormalContinuation::Present
        } else {
            NormalContinuation::Absent
        };
        Ok(BranchPlan::Complete(Outcome::Known(
            self.value_expression_with_continuation(
                ty,
                frame.condition_continuation.strict(branch_continuation),
            ),
        )))
    }

    fn resume_if_branch(
        &mut self,
        source: &SemanticSource<'_>,
        mut frame: Box<IfFrame>,
        outcome: Outcome<TypedExpression>,
    ) -> Result<BranchPlan, BodyFlow> {
        match outcome {
            Outcome::Known(branch) if !branch.normal_continuation.is_present() => {}
            Outcome::Known(branch) => {
                frame.any_normal_branch = true;
                if frame.expression.else_branch.is_some()
                    && let Some(mismatch) =
                        frame.results.include(self.signatures.types(), branch.ty)?
                {
                    let found = self.type_error(
                        source,
                        frame.origin,
                        "IF_BRANCH_TYPE_MISMATCH",
                        "if branch result types mismatch",
                        mismatch.data(self)?,
                    )?;
                    self.merge_poison(&mut frame.poison, &found)?;
                }
            }
            Outcome::Poisoned(found) => self.merge_poison(&mut frame.poison, &found)?,
            Outcome::Unperformed | Outcome::NotApplicable => frame.unperformed = true,
            Outcome::Deferred => frame.deferred = true,
        }
        self.advance_if(frame)
    }

    fn resume_match_scrutinee(
        &mut self,
        source: &SemanticSource<'_>,
        owner: ExpressionKey,
        expression: eglur_hir::MatchExpr,
        request: TypeRequest,
        outcome: Outcome<TypedExpression>,
    ) -> Result<BranchPlan, BodyFlow> {
        let mut frame = Box::new(MatchFrame {
            owner,
            strings: MatchStrings::default(),
            entries: Vec::with_capacity(expression.arms.len()),
            search: None,
            tuple_columns: search::TupleColumns::default(),
            // Only a failed guard carries changes into another arm.
            partition: expression
                .arms
                .iter()
                .any(|arm| arm.guard.is_some())
                .then(search::MatchPartition::default),
            expression,
            request,
            next_arm: 0,
            scrutinee_type: None,
            scrutinee_continuation: NormalContinuation::Absent,
            results: MatchResults::default(),
            poison: PendingPoison::default(),
            unperformed: false,
            deferred: false,
        });
        match outcome {
            Outcome::Known(value) => {
                frame.scrutinee_type = Some(value.ty);
                frame.scrutinee_continuation = value.normal_continuation;
                frame.search = self.match_search(value.ty)?;
            }
            Outcome::Poisoned(found) => frame.poison.include(&found)?,
            Outcome::Unperformed | Outcome::NotApplicable => frame.unperformed = true,
            Outcome::Deferred => frame.deferred = true,
        }
        self.advance_match(source, frame)
    }

    pub(super) fn advance_match(
        &mut self,
        source: &SemanticSource<'_>,
        mut frame: Box<MatchFrame>,
    ) -> Result<BranchPlan, BodyFlow> {
        if frame.next_arm < frame.expression.arms.len() {
            return Ok(BranchPlan::MatchArm {
                region: frame.region(),
                path: frame.scrutinee_continuation,
                frame,
            });
        }
        let validate = !frame.poison.has_poison() && !frame.unperformed && !frame.deferred;
        if validate
            && !self.match_arms.contains_key(&frame.owner)
            && let Some(search) = &frame.search
        {
            for &(later, earlier) in &search.shadow_warnings {
                if let (Some(later), Some(earlier)) = (
                    source.origin_span(self.pattern_origin(source, later)?),
                    source.origin_span(self.pattern_origin(source, earlier)?),
                ) {
                    crate::diagnostic::record_shadowed_arm(
                        self.diagnostics,
                        later.clone(),
                        earlier.clone(),
                    )?;
                }
            }
        }
        if validate
            && frame.results.failure_undecided
            && let Some(search) = &frame.search
        {
            self.demand_unimplemented(
                search.missing_entry_proof(),
                source,
                self.pattern_origin(source, frame.expression.arms[0].pattern)?,
            );
            return Ok(BranchPlan::Complete(Outcome::Unperformed));
        }
        while validate
            && let Some(leaf) = frame
                .search
                .as_ref()
                .and_then(ArmSearch::pending_final_leaf)
        {
            self.check_match_leaf(&mut frame.search, leaf)?;
        }
        let refinement = if validate
            && let Some(tuple) = frame.scrutinee_type
            && frame
                .search
                .as_ref()
                .is_some_and(ArmSearch::permits_tuple_refinement)
        {
            std::mem::take(&mut frame.tuple_columns).resolve(self, tuple, &frame.expression.arms)?
        } else {
            search::TupleRefinement::default()
        };
        if validate
            && (refinement.used_inhabitance
                || frame
                    .search
                    .as_ref()
                    .is_none_or(ArmSearch::uses_inhabitance))
        {
            let origin = self.pattern_origin(source, frame.expression.arms[0].pattern)?;
            if !self.recorder.require(
                CompileCapability::Typecheck(TypecheckCapability::AnalyzeInhabitance),
                SemanticLocation::origin(source.file(), origin),
            ) {
                return Ok(BranchPlan::Complete(Outcome::Unperformed));
            }
        }
        // A nested coverage failure can still need its enclosing pattern and guard bindings.
        let recovering = self
            .current_owner
            .is_some_and(|owner| self.rejected_coverage.body(owner).is_some());
        if (validate || recovering)
            && !frame.unperformed
            && !frame.deferred
            && let Some(checked) = frame.finish_patterns(refinement)
        {
            if validate {
                match self.validate_match_coverage(
                    source,
                    frame.expression.arms[0].pattern,
                    checked.coverage,
                )? {
                    Outcome::Known(()) => {}
                    Outcome::Poisoned(failure) => {
                        frame.poison.include(&failure)?;
                        if let Some(owner) = self.current_owner {
                            self.rejected_coverage
                                .record(owner, frame.owner.expression(), failure);
                        }
                    }
                    Outcome::Unperformed | Outcome::NotApplicable => frame.unperformed = true,
                    Outcome::Deferred => frame.deferred = true,
                }
            }
            if !frame.unperformed && !frame.deferred {
                let facts = frame
                    .entries
                    .into_iter()
                    .enumerate()
                    .map(|(i, entry)| MatchArmControl {
                        carrier: checked.carriers.as_ref().map(|carriers| carriers[i]),
                        ..entry
                    })
                    .collect::<Box<[_]>>();
                if let Some(existing) = self.match_arms.get(&frame.owner) {
                    if *existing != facts {
                        return Err(DuplicateFact.into());
                    }
                } else {
                    self.match_arms.insert(frame.owner, facts);
                }
            }
        } else if validate {
            frame.unperformed = true;
        }
        if let Some(poison) = frame.poison.take() {
            return Ok(BranchPlan::Complete(Outcome::Poisoned(poison)));
        }
        if frame.unperformed {
            return Ok(BranchPlan::Complete(Outcome::Unperformed));
        }
        if frame.deferred {
            return Ok(BranchPlan::Complete(Outcome::Deferred));
        }
        let (ty, continuation) = match frame.results.prefix() {
            Some(ty) => (ty, frame.scrutinee_continuation),
            None => (self.signatures.types().never(), NormalContinuation::Absent),
        };
        Ok(BranchPlan::Complete(Outcome::Known(
            self.value_expression_with_continuation(ty, continuation),
        )))
    }

    pub(super) fn prepare_match_arm(
        &mut self,
        context: BodyContext<'_, '_>,
        mut frame: Box<MatchFrame>,
    ) -> Result<BranchPlan, BodyFlow> {
        let BodyContext { module, body, .. } = context;
        let arm = &frame.expression.arms[frame.next_arm];
        let use_nested = frame.search.as_ref().is_some_and(ArmSearch::checks_nested);
        let pattern = if let Some(expected) = frame.scrutinee_type {
            self.type_match_pattern(context, arm.pattern, expected, frame.search.as_ref())?
        } else {
            Outcome::Unperformed
        };
        // Missing input cannot prove an arm dead; independent arm type errors still count.
        let mut entry = if frame.scrutinee_type.is_some() {
            frame.scrutinee_continuation
        } else {
            NormalContinuation::Present
        };
        let mut constructors = None;
        if !matches!(pattern, Outcome::Known(_))
            && let Some(search) = &mut frame.search
        {
            search.skip_unchecked_pattern();
        }
        match pattern {
            Outcome::Known(patterns) => {
                self.install_match_bindings(module, arm.pattern)?;
                let multiple = patterns.len() > 1;
                if arm.guard.is_none() {
                    frame.tuple_columns.count_rows(patterns.len());
                }
                let mut selection = frame.search.as_mut().map(ArmSearch::begin_arm);
                for mut pattern in patterns {
                    let restriction = self.selected_variant_restriction(&pattern)?;
                    if arm.guard.is_none()
                        && let Some(test) =
                            pattern.take_field_test(&mut frame.strings, context.source.file())?
                    {
                        frame.tuple_columns.record(frame.next_arm, test);
                    }
                    let (pattern, row, required_tuples) = pattern.for_search(
                        &mut frame.strings,
                        context.source.file(),
                        use_nested,
                    )?;
                    if let Some(partition) = &mut frame.partition {
                        partition.observe(frame.next_arm, &pattern);
                    }
                    let refine_guard = arm.guard.is_some()
                        && self.recorder.supports(CompileCapability::Typecheck(
                            TypecheckCapability::AnalyzeInhabitance,
                        ));
                    while let Some(leaf) = frame
                        .search
                        .as_ref()
                        .and_then(|search| search.pending_leaf(&pattern, refine_guard))
                    {
                        self.check_match_leaf(&mut frame.search, leaf)?;
                    }
                    if let (Some(search), Some(selection)) = (&mut frame.search, &mut selection) {
                        let witness = if search.needs_witness(&pattern) {
                            self.match_entry_possibility(
                                pattern.witness.as_ref(),
                                &required_tuples,
                            )?
                        } else {
                            (Possibility::Unclassified, false)
                        };
                        let path = search.enter(arm, pattern, row, witness, restriction);
                        search.include_alternative(selection, path, arm.guard.is_some());
                    }
                }
                if let (Some(search), Some(selection)) = (&mut frame.search, selection) {
                    let (path, heads) = search.finish_arm(selection, arm.pattern, multiple);
                    entry = entry.strict(path);
                    constructors = heads;
                }
            }
            Outcome::Poisoned(found) => {
                self.bind_pattern_poison(module, body, arm.pattern, found.clone())?;
                frame.poison.include(&found)?;
            }
            Outcome::Unperformed | Outcome::NotApplicable => frame.unperformed = true,
            Outcome::Deferred => frame.deferred = true,
        }
        frame.entries.push(MatchArmControl {
            entry,
            constructors,
            carrier: None,
            tests: Vec::new(),
        });
        if let Some(guard) = &arm.guard {
            let bool_ty = self.primitive(PrimitiveType::Bool)?;
            return Ok(BranchPlan::Expression {
                expression: guard.condition,
                request: TypeRequest::local(Some(bool_ty)),
                continuation: BranchContinuation::MatchGuard { frame, bool_ty },
                path: entry,
            });
        }
        Ok(frame.body_plan(entry))
    }

    fn check_match_leaf(
        &mut self,
        search: &mut Option<ArmSearch>,
        ty: TypeId,
    ) -> Result<(), BodyFlow> {
        if self.recorder.supports(CompileCapability::Typecheck(
            TypecheckCapability::AnalyzeInhabitance,
        )) {
            if let Some(search) = search {
                search.check_leaf(
                    ty,
                    self.match_domains
                        .payload(self.signatures, self.inhabitance, ty)?,
                );
            }
        } else {
            *search = None;
        }
        Ok(())
    }

    fn resume_match_guard(
        &mut self,
        source: &SemanticSource<'_>,
        mut frame: Box<MatchFrame>,
        bool_ty: TypeId,
        outcome: Outcome<TypedExpression>,
    ) -> Result<BranchPlan, BodyFlow> {
        let guard = frame.expression.arms[frame.next_arm]
            .guard
            .as_ref()
            .expect("guard continuation requires a guard");
        let condition = guard.condition;
        let guard_continuation = match outcome {
            Outcome::Known(value) => {
                if value.ty != bool_ty {
                    let found = self.type_error(
                        source,
                        self.expression_origin(source, condition)?,
                        "MATCH_GUARD_TYPE_MISMATCH",
                        "match guard must have type Bool",
                        BTreeMap::from([
                            (
                                Box::<str>::from("expected_type"),
                                DiagnosticDataValue::from("Bool"),
                            ),
                            (
                                Box::<str>::from("actual_type"),
                                DiagnosticDataValue::from(self.format_type(value.ty)?),
                            ),
                        ]),
                    )?;
                    frame.poison.include(&found)?;
                }
                if value.ty == bool_ty
                    && !value.normal_continuation.is_present()
                    && let Some(search) = &mut frame.search
                {
                    search.stop_matched();
                }
                frame.entries[frame.next_arm]
                    .entry
                    .strict(value.normal_continuation)
            }
            Outcome::Poisoned(found) => {
                frame.poison.include(&found)?;
                NormalContinuation::Absent
            }
            Outcome::Unperformed | Outcome::NotApplicable => {
                frame.unperformed = true;
                NormalContinuation::Absent
            }
            Outcome::Deferred => {
                frame.deferred = true;
                NormalContinuation::Absent
            }
        };
        if guard_continuation.is_present() {
            self.record_control_transfer(
                ControlTransferSource::Expression(ExpressionKey::new(
                    frame.owner.module(),
                    condition,
                )),
                ControlTransferKind::MatchGuardFalse,
                frame.region(),
            )?;
        }
        Ok(frame.body_plan(guard_continuation))
    }

    fn resume_match_value(
        &mut self,
        source: &SemanticSource<'_>,
        mut frame: Box<MatchFrame>,
        guard_continuation: NormalContinuation,
        outcome: Outcome<TypedExpression>,
    ) -> Result<BranchPlan, BodyFlow> {
        match outcome {
            Outcome::Known(value)
                if !guard_continuation.is_present()
                    || !value.normal_continuation.is_present()
                    || frame.scrutinee_type.is_some() && frame.search.is_none() => {}
            Outcome::Known(value) => {
                let conditional = frame
                    .search
                    .as_ref()
                    .is_some_and(ArmSearch::conditional_result);
                if let Some(mismatch) =
                    frame
                        .results
                        .include(self.signatures.types(), value.ty, conditional)?
                {
                    let found = self.type_error(
                        source,
                        self.expression_origin(
                            source,
                            frame.expression.arms[frame.next_arm].value,
                        )?,
                        "MATCH_ARM_TYPE_MISMATCH",
                        "match arm result types mismatch",
                        mismatch.data(self)?,
                    )?;
                    frame.poison.include(&found)?;
                }
            }
            Outcome::Poisoned(found) => frame.poison.include(&found)?,
            Outcome::Unperformed | Outcome::NotApplicable => frame.unperformed = true,
            Outcome::Deferred
                if frame
                    .results
                    .disputed_context(frame.request.expected_type()) =>
            {
                frame.results.defer_contextual_value();
            }
            Outcome::Deferred => frame.deferred = true,
        }
        frame.next_arm += 1;
        Ok(BranchPlan::CompleteMatchArm(frame))
    }
}
