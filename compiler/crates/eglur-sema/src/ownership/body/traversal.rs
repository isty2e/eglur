use super::*;
use crate::{ArgumentPassing, InvocationTarget, ReferenceMutability, body_types::ConstructorSet};

#[derive(Clone, Copy, Eq, PartialEq)]
enum Demand {
    Value,
    BorrowPlace,
    WriteTarget,
    Discard,
    Unresolved,
}

struct BlockFrame<'hir> {
    remaining: std::slice::Iter<'hir, StmtId>,
    region: ControlRegionKey,
    origin: OriginId,
    yielded: Option<(Route, ExpressionFlow)>,
}

enum ValueSequenceKind {
    Call {
        in_flight: Vec<(OriginId, BTreeSet<LocalBindingId>)>,
    },
    Tuple {
        index: usize,
        provenance: ValueProvenance,
    },
    Inputs,
    Unresolved,
}

struct ValueSequence {
    remaining: std::vec::IntoIter<(ExprId, ArgumentPassing)>,
    kind: ValueSequenceKind,
    handoff: Handoff,
}

impl ValueSequence {
    fn new(values: impl IntoIterator<Item = ExprId>, kind: ValueSequenceKind) -> Self {
        Self {
            remaining: values
                .into_iter()
                .map(|value| (value, ArgumentPassing::Value))
                .collect::<Vec<_>>()
                .into_iter(),
            kind,
            handoff: Handoff::Supplied,
        }
    }
}

struct IfFrame {
    owner: ExpressionKey,
    remaining: std::array::IntoIter<(IfBranch, Option<ExprId>), 3>,
    input: Route,
    branches: Alternatives,
    result: NormalValues,
}

struct MatchFrame<'hir> {
    owner: ExpressionKey,
    remaining: std::iter::Enumerate<std::slice::Iter<'hir, eglur_hir::MatchArm>>,
    input: Route,
    branches: MatchPaths,
    subject: ValueProvenance,
    result: NormalValues,
    carrier: Option<OriginId>,
    search: SearchRoutes,
    local_regions: ArmScopes,
}

struct NormalValues {
    route: Route,
    live: Option<ExpressionFlow>,
    written: Handoff,
}

impl Default for NormalValues {
    fn default() -> Self {
        Self {
            route: Route::Absent,
            live: None,
            written: Handoff::Supplied,
        }
    }
}

impl NormalValues {
    fn include(&mut self, flow: &mut ExpressionFlow, state: &FlowState) {
        self.route = self.route.join(state.route);
        if !state.has_input() {
            self.written.require(flow.handoff);
            return;
        }
        let flow = std::mem::take(flow);
        if let Some(joined) = &mut self.live {
            joined.handoff.require(flow.handoff);
            joined
                .provenance
                .join_choice(flow.provenance, state.split_guard_stamp());
        } else {
            self.live = Some(flow);
        }
    }

    fn finish(self, state: &mut FlowState) -> ExpressionFlow {
        state.route = self.route;
        // A written-only match still checks its subject, but never supplies a live arm.
        self.live.unwrap_or(ExpressionFlow {
            handoff: self.written,
            provenance: ValueProvenance::default(),
        })
    }
}

struct SearchRoutes {
    whole: bool,
    lanes: [Route; 2],
}

impl SearchRoutes {
    fn matched(&self, constructors: Option<ConstructorSet>) -> [bool; 2] {
        if self.whole {
            constructors.expect("whole constructor entries").0
        } else {
            [true, false]
        }
    }

    fn enter(&self, constructors: Option<ConstructorSet>) -> Route {
        self.matched(constructors)
            .into_iter()
            .zip(self.lanes)
            .fold(Route::Absent, |joined, (selected, lane)| {
                joined.join(lane.restrict(selected))
            })
    }

    fn block_false(&mut self, constructors: Option<ConstructorSet>, cause: Witness) {
        for (selected, lane) in self.matched(constructors).into_iter().zip(&mut self.lanes) {
            if selected {
                *lane = lane.requiring(Handoff::Withheld(cause));
            }
        }
    }
}

#[derive(Default)]
struct ArmScopes(BTreeMap<ControlRegionKey, bool>);

impl ArmScopes {
    fn survives(
        &mut self,
        owner: ExpressionKey,
        id: LocalBindingId,
        types: &BodyTypes,
    ) -> Option<bool> {
        let FactState::Known(local) = types.local(id) else {
            return None;
        };
        let mut region = local.region();
        let mut path = Vec::new();
        let survives = loop {
            if matches!(region, ControlRegionKey::MatchArm { owner: arm_owner, .. } if *arm_owner == owner)
            {
                break false;
            }
            if let Some(&known) = self.0.get(region) {
                break known;
            }
            path.push(region.clone());
            let FactState::Known(fact) = types.region(region) else {
                return None;
            };
            let Some(parent) = fact.parent() else {
                break true;
            };
            region = parent;
        };
        for region in path {
            self.0.insert(region, survives);
        }
        Some(survives)
    }
}

impl<'hir> MatchFrame<'hir> {
    fn schedule_value(
        self,
        analyzer: &mut BodyAnalyzer<'_>,
        state: &mut FlowState,
        region: ControlRegionKey,
        arm: &eglur_hir::MatchArm,
        carrier: Option<CarrierArm>,
        pending: &mut Vec<Step<'hir>>,
    ) -> Result<(), OwnershipAnalysisError> {
        if state.has_input() {
            self.branches.select_body(state);
            if let Some(binding) = carrier.and_then(CarrierArm::binding) {
                analyzer.introduce_root(binding, Handoff::Supplied, state)?;
            }
        }
        pending.push(Step::MatchValue(self, region, arm.origin));
        pending.push(Step::Expression(arm.value, Demand::Value, None));
        Ok(())
    }
}

enum TransferKind {
    Return,
    Yield,
}

#[derive(Clone, Copy)]
enum ProjectionReceiver {
    LocalAlias(LocalBindingId),
    Value,
}

enum Step<'hir> {
    FinishCoverage(&'hir Poison, usize),
    Expression(ExprId, Demand, Option<ControlRegionKey>),
    Dereference(ExpressionKey, OriginId),
    Statement(StmtId),
    FinishExpression(ExpressionKey, OriginId),
    Borrow(ExprId, ReferenceMutability),
    Reference(ExprId),
    Projection {
        expression: ExpressionKey,
        origin: OriginId,
        index: &'hir str,
        receiver: ProjectionReceiver,
    },
    Recoverable,
    IfCondition(ExpressionKey, &'hir eglur_hir::IfExpr),
    IfNext(IfFrame),
    IfValue(IfFrame),
    MatchSubject(ExpressionKey, &'hir eglur_hir::MatchExpr),
    MatchNext(MatchFrame<'hir>),
    MatchGuard(
        MatchFrame<'hir>,
        ControlRegionKey,
        &'hir eglur_hir::MatchArm,
        Option<CarrierArm>,
        Option<GuardScope>,
        bool,
    ),
    MatchValue(MatchFrame<'hir>, ControlRegionKey, OriginId),
    BlockNext(BlockFrame<'hir>),
    BlockValue(BlockFrame<'hir>, bool),
    ValuesNext(ValueSequence),
    Value(ValueSequence, ExprId, ArgumentPassing),
    CallCallee(ValueSequence, ExprId),
    Let(PatternId, ExprId),
    AssignmentTarget(ExprId, ExprId),
    AssignmentValue(ExprId),
    DiscardResult,
    TryPayload,
    Transfer(StatementKey, OriginId, TransferKind),
}

impl<'hir> BodyAnalyzer<'hir> {
    pub(super) fn visit_expression(
        &mut self,
        expression: ExprId,
        state: &mut FlowState,
        region_override: Option<ControlRegionKey>,
    ) -> Result<ExpressionFlow, OwnershipAnalysisError> {
        let mut collectors = Collectors::default();
        let mut pending = vec![Step::Expression(expression, Demand::Value, region_override)];
        let mut flow = ExpressionFlow::default();
        while let Some(step) = pending.pop() {
            match step {
                Step::Expression(id, demand, region) => {
                    if let Some(cause) = self.recovery.and_then(|recovery| recovery.sites.get(&id))
                    {
                        pending.push(Step::FinishCoverage(cause, self.failures.len()));
                    }
                    if let Some(
                        region @ (ControlRegionKey::Result(_) | ControlRegionKey::Checked(_)),
                    ) = &region
                    {
                        collectors.enter(region.clone(), state);
                        pending.push(Step::Recoverable);
                    }
                    self.schedule_expression(id, region, demand, state, &mut flow, &mut pending)?;
                }
                Step::FinishCoverage(cause, before) => {
                    if self.failures.len() != before {
                        self.superseded_coverage.push(cause.clone());
                    }
                }
                Step::Statement(id) => {
                    self.schedule_statement(id, state, &mut flow, &mut pending)?;
                }
                Step::FinishExpression(key, origin) => {
                    if self.poisoned_value(key) {
                        state.route = Route::Absent;
                        flow = ExpressionFlow::default();
                        continue;
                    }
                    self.check_side_exits(key, origin, state, flow.handoff, &mut collectors)?;
                    if let FactState::Known(typed) = self.body_types.expression(key) {
                        state.route = state
                            .route
                            .restrict(typed.normal_continuation() == NormalContinuation::Present);
                        if flow.handoff != Handoff::Supplied
                            && self
                                .signatures
                                .types()
                                .ownership_root(typed.ty())?
                                .is_none()
                        {
                            flow.handoff = Handoff::Supplied;
                        }
                    }
                }
                Step::Dereference(key, origin) => {
                    if let FactState::Known(typed) = self.body_types.expression(key) {
                        let types = self.signatures.types();
                        if types.ownership_root(typed.ty())?.is_some() {
                            flow.handoff = self.reject_borrow(origin);
                        }
                        // Reading a plain value ends the reference use at the read.
                        if !flow.provenance.is_empty()
                            && !self.value_carries_reference(typed.ty())?
                        {
                            flow.provenance = ValueProvenance::default();
                        }
                    }
                }
                Step::Borrow(value, mode) => {
                    if mode == ReferenceMutability::Shared
                        && let Some(binding) = self.tentative_place(value)?
                    {
                        self.use_binding(binding, self.expression_origin(value)?, state);
                        flow = ExpressionFlow {
                            provenance: ValueProvenance::direct(BTreeSet::from([binding])),
                            handoff: Handoff::Supplied,
                        };
                    } else {
                        pending.push(Step::Reference(value));
                        pending.push(Step::Expression(value, Demand::BorrowPlace, None));
                    }
                }
                Step::Reference(value) => {
                    let mut borrowed = flow.provenance.borrowed();
                    borrowed.extend(self.place_provenance(value, state)?);
                    flow.provenance = borrowed;
                    flow.handoff = Handoff::Supplied;
                }
                Step::Projection {
                    expression: key,
                    origin,
                    index,
                    receiver,
                } => {
                    let index = index.parse::<usize>().map_err(|_| {
                        OwnershipAnalysisError::InvalidTupleProjectionIndex {
                            expression: key,
                            index: index.into(),
                        }
                    })?;
                    flow.provenance = match receiver {
                        ProjectionReceiver::LocalAlias(binding) => state
                            .alias(binding)
                            .map(|provenance| provenance.projected(index))
                            .unwrap_or_default(),
                        ProjectionReceiver::Value => flow.provenance.projected(index),
                    };
                    self.use_roots(&flow.provenance.roots(), origin, state);
                }
                Step::Recoverable => collectors.finish(state, &mut flow),
                Step::IfCondition(owner, expression) => {
                    pending.push(Step::IfNext(IfFrame {
                        owner,
                        remaining: [
                            (IfBranch::Then, Some(expression.then_branch)),
                            (IfBranch::Else, expression.else_branch),
                            (IfBranch::Unknown, expression.unknown_branch),
                        ]
                        .into_iter(),
                        input: state.route,
                        branches: Alternatives::begin(state),
                        result: NormalValues::default(),
                    }));
                }
                Step::IfNext(frame) => {
                    self.schedule_if_branch(frame, state, &mut flow, &mut pending);
                }
                Step::IfValue(mut frame) => {
                    frame.result.include(&mut flow, state);
                    frame.branches.finish_arm(state, state.has_input());
                    state.route = frame.input;
                    pending.push(Step::IfNext(frame));
                }
                Step::MatchSubject(owner, value) => {
                    let key = ExpressionKey::new(self.module, value.scrutinee);
                    let FactState::Known(typed) = self.body_types.expression(key) else {
                        return Err(OwnershipAnalysisError::MissingExpressionType(key));
                    };
                    let subject = if self.value_carries_reference(typed.ty())? {
                        std::mem::take(&mut flow.provenance)
                    } else {
                        ValueProvenance::default()
                    };
                    let root = self.signatures.types().ownership_root(typed.ty())?;
                    let carrier = match root {
                        Some(crate::OwnershipRoot::Direct { .. }) => {
                            if flow.handoff == Handoff::Supplied {
                                self.unperformed = true;
                            }
                            None
                        }
                        Some(_) => {
                            if flow.handoff == Handoff::Supplied
                                && typed.place().is_some()
                                && self.named_root(value.scrutinee)?.is_none()
                            {
                                self.unperformed = true;
                            }
                            Some(self.expression_origin(value.scrutinee)?)
                        }
                        None => None,
                    };
                    if root.is_some() {
                        state.route = state.route.requiring(flow.handoff);
                    }
                    let whole = self.body_types.has_whole_constructor_entries(owner);
                    pending.push(Step::MatchNext(MatchFrame {
                        owner,
                        remaining: value.arms.iter().enumerate(),
                        input: state.route,
                        search: SearchRoutes {
                            whole,
                            lanes: [state.route; 2],
                        },
                        branches: MatchPaths::begin(
                            state,
                            owner,
                            whole && value.arms.iter().any(|arm| arm.guard.is_some()),
                        ),
                        subject,
                        result: NormalValues::default(),
                        carrier,
                        local_regions: ArmScopes::default(),
                    }));
                }
                Step::MatchNext(mut frame) => {
                    if let Some((arm, value)) = frame.remaining.next() {
                        let region = ControlRegionKey::MatchArm {
                            owner: frame.owner,
                            arm,
                        };
                        let control = self.body_types.match_arm(&region);
                        frame
                            .branches
                            .enter(state, control.and_then(|control| control.constructors));
                        state.route = frame
                            .search
                            .enter(control.and_then(|c| c.constructors))
                            .restrict(control.is_some_and(|c| c.can_enter()));
                        if control.is_none() {
                            self.unperformed = true;
                        }
                        if state.has_input() {
                            self.bind_pattern_provenance(value.pattern, &frame.subject, state)?;
                        }
                        let carrier_arm = if let Some(scrutinee) = frame.carrier {
                            let fact = control.and_then(|control| control.carrier());
                            match fact {
                                Some(arm)
                                    if arm.may_select_present() && arm.binding().is_none() =>
                                {
                                    let origin = self
                                        .body
                                        .pattern(value.pattern)
                                        .ok_or(OwnershipAnalysisError::WrongBodyPattern(
                                            value.pattern,
                                        ))?
                                        .origin();
                                    self.failures.push(OwnershipFailure::at(
                                        self.owner,
                                        origin,
                                        OwnershipCause::UnboundMatchPayload { scrutinee },
                                    ));
                                }
                                None => self.unperformed = true,
                                Some(_) => {}
                            }
                            fact
                        } else {
                            None
                        };
                        if let Some(guard) = &value.guard {
                            let held_payload = frame.carrier.filter(|_| {
                                state.has_input()
                                    && carrier_arm.is_some_and(CarrierArm::may_select_present)
                            });
                            if let Some(scrutinee) = held_payload {
                                self.pending_payloads.push((region.clone(), scrutinee));
                            }
                            if let Some(binding) = carrier_arm.and_then(CarrierArm::binding) {
                                self.tentative.insert(binding);
                            }
                            self.guard_serial += 1;
                            let parent = state.begin_guard(self.guard_serial);
                            pending.push(Step::MatchGuard(
                                frame,
                                region,
                                value,
                                carrier_arm,
                                parent,
                                held_payload.is_some(),
                            ));
                            pending.push(Step::Expression(guard.condition, Demand::Value, None));
                        } else {
                            frame.schedule_value(
                                self,
                                state,
                                region,
                                value,
                                carrier_arm,
                                &mut pending,
                            )?;
                        }
                    } else {
                        let ordered = matches!(frame.branches, MatchPaths::Ordered);
                        state.route = frame.input;
                        frame.branches.finish(state);
                        flow = frame.result.finish(state);
                        if ordered {
                            flow.provenance
                                .forget_constructors(state.split_guard_stamp());
                        }
                    }
                }
                Step::MatchGuard(mut frame, region, arm, carrier_arm, parent, held_payload) => {
                    let guard = state.end_guard(parent);
                    if let Some(guard) = &arm.guard
                        && self.poisoned_value(ExpressionKey::new(self.module, guard.condition))
                    {
                        frame.search.lanes = [Route::Absent; 2];
                    }
                    if let Some(arm) = carrier_arm {
                        if held_payload {
                            let held = self.pending_payloads.pop().expect("active carrier guard");
                            debug_assert_eq!(held.0, region);
                        }
                        if let Some(binding) = arm.binding() {
                            self.tentative.remove(&binding);
                        }
                    }
                    if let Route::Blocked(cause) = state.route {
                        let constructors = self
                            .body_types
                            .match_arm(&region)
                            .and_then(|c| c.constructors);
                        frame.search.block_false(constructors, cause);
                    }
                    if state.has_input()
                        && !frame.branches.guard_false(state, guard, |id| {
                            frame
                                .local_regions
                                .survives(frame.owner, id, self.body_types)
                        })
                    {
                        self.unperformed = true;
                    }
                    frame.schedule_value(self, state, region, arm, carrier_arm, &mut pending)?;
                }
                Step::MatchValue(mut frame, region, origin) => {
                    self.check_transfer_source(
                        &ControlTransferSource::RegionCompletion(region),
                        origin,
                        false,
                        state,
                    );
                    frame.result.include(&mut flow, state);
                    frame.branches.finish_arm(state, state.has_input());
                    state.route = frame.input;
                    pending.push(Step::MatchNext(frame));
                }
                Step::BlockNext(mut frame) => {
                    if let Some(&statement) = frame.remaining.next() {
                        let yields = matches!(
                            self.body.statement(statement).map(eglur_hir::Stmt::kind),
                            Some(StmtKind::Yield(_))
                        );
                        pending.push(Step::BlockValue(frame, yields));
                        pending.push(Step::Statement(statement));
                    } else if let Some((route, value)) = frame.yielded {
                        state.route = route;
                        flow = value;
                    } else {
                        self.check_transfer_source(
                            &ControlTransferSource::RegionCompletion(frame.region),
                            frame.origin,
                            true,
                            state,
                        );
                        flow = ExpressionFlow::default();
                    }
                }
                Step::BlockValue(mut frame, yields) => {
                    if yields && frame.yielded.is_none() {
                        frame.yielded = Some((state.route, std::mem::take(&mut flow)));
                        state.route = Route::Absent;
                    }
                    pending.push(Step::BlockNext(frame));
                }
                Step::ValuesNext(mut sequence) => {
                    if let Some((value, passing)) = sequence.remaining.next() {
                        let child = match (&sequence.kind, passing) {
                            (ValueSequenceKind::Unresolved, _) => {
                                Step::Expression(value, Demand::Unresolved, None)
                            }
                            (_, ArgumentPassing::BorrowPlace(mode)) => Step::Borrow(value, mode),
                            (_, ArgumentPassing::Value | ArgumentPassing::BorrowTemporary(_)) => {
                                Step::Expression(value, Demand::Value, None)
                            }
                        };
                        pending.push(Step::Value(sequence, value, passing));
                        pending.push(child);
                        continue;
                    }
                    flow = ExpressionFlow {
                        handoff: sequence.handoff,
                        provenance: match sequence.kind {
                            ValueSequenceKind::Call { in_flight } => {
                                self.check_in_flight(&in_flight, state);
                                ValueProvenance::default()
                            }
                            ValueSequenceKind::Tuple { provenance, .. } => provenance,
                            ValueSequenceKind::Inputs | ValueSequenceKind::Unresolved => {
                                ValueProvenance::default()
                            }
                        },
                    };
                }
                Step::Value(mut sequence, value, passing) => {
                    if !matches!(passing, ArgumentPassing::BorrowPlace(_)) {
                        sequence.handoff.require(flow.handoff);
                    }
                    match &mut sequence.kind {
                        ValueSequenceKind::Call { in_flight } if state.has_input() => {
                            self.retain_in_flight(value, &flow.provenance, in_flight)?;
                        }
                        ValueSequenceKind::Tuple { index, provenance } => {
                            provenance
                                .extend(std::mem::take(&mut flow.provenance).prefixed(*index));
                            *index += 1;
                        }
                        _ => {}
                    }
                    pending.push(Step::ValuesNext(sequence));
                }
                Step::CallCallee(mut sequence, callee) => {
                    let ValueSequenceKind::Call { in_flight } = &mut sequence.kind else {
                        unreachable!("only calls schedule a callee");
                    };
                    if state.has_input() {
                        self.retain_in_flight(callee, &flow.provenance, in_flight)?;
                    }
                    pending.push(Step::ValuesNext(sequence));
                }
                Step::Let(pattern, initializer) => {
                    if !self.poisoned_value(ExpressionKey::new(self.module, initializer)) {
                        self.bind_let_pattern(pattern, &flow, state)?;
                    }
                    flow = ExpressionFlow::default();
                }
                Step::AssignmentTarget(target, value) => {
                    pending.push(Step::AssignmentValue(target));
                    pending.push(Step::Expression(value, Demand::Value, None));
                }
                Step::AssignmentValue(target) => {
                    if state.has_input()
                        && let Some(binding) = self.expression_local(target)?
                        && self.binding_contains_reference(binding)?
                    {
                        self.record_local_region(binding);
                        state.set_alias(binding, std::mem::take(&mut flow.provenance));
                    }
                    flow = ExpressionFlow::default();
                }
                Step::DiscardResult => flow = ExpressionFlow::default(),
                Step::TryPayload => flow.provenance = ValueProvenance::default(),
                Step::Transfer(key, origin, kind) => {
                    self.check_transfer_source(
                        &ControlTransferSource::Statement(key),
                        origin,
                        false,
                        state,
                    );
                    if matches!(kind, TransferKind::Return) {
                        flow = ExpressionFlow::default();
                        state.route = Route::Absent;
                    }
                }
            }
        }
        Ok(flow)
    }

    fn schedule_expression(
        &mut self,
        id: ExprId,
        region_override: Option<ControlRegionKey>,
        demand: Demand,
        state: &mut FlowState,
        flow: &mut ExpressionFlow,
        pending: &mut Vec<Step<'hir>>,
    ) -> Result<(), OwnershipAnalysisError> {
        let expression = self
            .body
            .expression(id)
            .ok_or(OwnershipAnalysisError::WrongBodyExpression(id))?;
        let origin = expression.origin();
        let key = ExpressionKey::new(self.module, id);
        pending.push(Step::FinishExpression(key, origin));
        *flow = ExpressionFlow::default();
        if state.has_input()
            && matches!(
                expression.kind(),
                ExprKind::If(_)
                    | ExprKind::Match(_)
                    | ExprKind::Result(_)
                    | ExprKind::Checked(_)
                    | ExprKind::Binary {
                        operator: eglur_hir::BinaryOperator::LogicalAnd
                            | eglur_hir::BinaryOperator::LogicalOr,
                        ..
                    }
            )
        {
            state.note_guard_split();
        }
        match expression.kind() {
            ExprKind::Block { statements } => pending.push(Step::BlockNext(BlockFrame {
                remaining: statements.iter(),
                region: region_override.unwrap_or(ControlRegionKey::Block(key)),
                origin,
                yielded: None,
            })),
            ExprKind::Own(_) | ExprKind::Move(_) | ExprKind::DropOwn { .. } => {
                *flow = self.visit_ownership_operation(key, origin, state)?;
            }
            ExprKind::Name(_) => {
                *flow = self.visit_name(id, origin, demand == Demand::Value, state)?
            }
            ExprKind::Reference { value, mutability } => {
                let mode = match mutability {
                    eglur_hir::Mutability::Immutable => ReferenceMutability::Shared,
                    eglur_hir::Mutability::Mutable => ReferenceMutability::Mutable,
                };
                pending.push(Step::Borrow(*value, mode));
            }
            ExprKind::Group(inner) | ExprKind::Unsafe(inner) => {
                pending.push(Step::Expression(*inner, demand, None));
            }
            ExprKind::Unary { operand, operator } => {
                if *operator == eglur_hir::UnaryOperator::Dereference && demand == Demand::Value {
                    pending.push(Step::Dereference(key, origin));
                }
                pending.push(Step::Expression(*operand, Demand::Value, None));
            }
            ExprKind::Binary { left, right, .. } => pending.push(Step::ValuesNext(
                ValueSequence::new([*left, *right], ValueSequenceKind::Inputs),
            )),
            ExprKind::Call(call) => self.schedule_call(
                key,
                Some(call.callee),
                call.arguments.iter().map(|argument| argument.value),
                pending,
            )?,
            ExprKind::CatalogCall(call) => self.schedule_call(
                key,
                None,
                call.arguments.iter().map(|argument| argument.value),
                pending,
            )?,
            ExprKind::DTypeCall(call) => self.schedule_call(
                key,
                Some(call.callee),
                call.arguments.iter().map(|argument| argument.value),
                pending,
            )?,
            ExprKind::Member { receiver, .. } => {
                if !matches!(
                    self.names.fact(ResolutionKey::Expression {
                        module: self.module,
                        expression: id,
                    }),
                    FactState::Known(ResolvedName::TypeMemberOwner(_))
                ) {
                    pending.push(Step::Expression(*receiver, Demand::Unresolved, None));
                }
            }
            ExprKind::TupleProjection { receiver, index } => {
                if self.poisoned_value(key) {
                    pending.push(Step::Expression(*receiver, Demand::Value, None));
                    return Ok(());
                }
                let projection_receiver = if let Some(binding) = self.expression_local(*receiver)?
                    && self.binding_contains_reference(binding)?
                {
                    state.route = state.route.restrict(
                        self.expression_continues(ExpressionKey::new(self.module, *receiver), true),
                    );
                    ProjectionReceiver::LocalAlias(binding)
                } else {
                    ProjectionReceiver::Value
                };
                // Alias projections queue no receiver work before their state lookup.
                pending.push(Step::Projection {
                    expression: key,
                    origin,
                    index,
                    receiver: projection_receiver,
                });
                if matches!(projection_receiver, ProjectionReceiver::Value) {
                    pending.push(Step::Expression(*receiver, Demand::Value, None));
                }
            }
            ExprKind::Try(operand) => {
                pending.push(Step::TryPayload);
                pending.push(Step::Expression(*operand, Demand::Value, None));
            }
            ExprKind::Result(inner) | ExprKind::Checked(inner) => {
                let region = if matches!(expression.kind(), ExprKind::Result(_)) {
                    ControlRegionKey::Result(key)
                } else {
                    ControlRegionKey::Checked(key)
                };
                pending.push(Step::Expression(*inner, Demand::Value, Some(region)));
            }
            ExprKind::If(value) => {
                pending.push(Step::IfCondition(key, value));
                pending.push(Step::Expression(value.condition, Demand::Value, None));
            }
            ExprKind::Match(value) => {
                let scrutinee = ExpressionKey::new(self.module, value.scrutinee);
                let subject = self.body_types.expression(scrutinee);
                if matches!(subject, FactState::Known(_)) {
                    pending.push(Step::MatchSubject(key, value));
                    pending.push(Step::Expression(value.scrutinee, Demand::Value, None));
                } else {
                    if !self.poisoned_value(scrutinee) {
                        self.unperformed = true;
                    }
                    let children = [value.scrutinee]
                        .into_iter()
                        .chain(value.arms.iter().flat_map(|arm| {
                            arm.guard
                                .iter()
                                .map(|guard| guard.condition)
                                .chain([arm.value])
                        }));
                    pending.push(Step::ValuesNext(ValueSequence::new(
                        children,
                        ValueSequenceKind::Unresolved,
                    )));
                }
            }
            ExprKind::Tuple(values) => pending.push(Step::ValuesNext(ValueSequence::new(
                values.iter().copied(),
                ValueSequenceKind::Tuple {
                    index: 0,
                    provenance: ValueProvenance::default(),
                },
            ))),
            ExprKind::Array(values) => pending.push(Step::ValuesNext(ValueSequence::new(
                values.iter().copied(),
                ValueSequenceKind::Inputs,
            ))),
            ExprKind::Map(entries) => pending.push(Step::ValuesNext(ValueSequence::new(
                entries.iter().flat_map(|entry| [entry.key, entry.value]),
                ValueSequenceKind::Inputs,
            ))),
            ExprKind::StructLiteral { fields, .. } => {
                pending.push(Step::ValuesNext(ValueSequence::new(
                    fields.iter().map(|field| field.value),
                    ValueSequenceKind::Inputs,
                )));
            }
            ExprKind::VariantConstructor { payload, .. } => {
                let values = match payload {
                    ConstructorPayload::Absent => Vec::new(),
                    ConstructorPayload::Tuple(values) => values.to_vec(),
                    ConstructorPayload::Named(fields) => {
                        fields.iter().map(|field| field.value).collect()
                    }
                };
                pending.push(Step::ValuesNext(ValueSequence::new(
                    values,
                    ValueSequenceKind::Inputs,
                )));
            }
            ExprKind::ReduceByCandidate(candidate) => {
                match self.body_types.reduce_by_commitment(key) {
                    FactState::Known(ReduceByCommitment::Ordinary) => {
                        let ordinary = candidate
                            .ordinary
                            .as_ref()
                            .expect("ordinary commitment retains an ordinary candidate");
                        self.schedule_call(
                            key,
                            Some(ordinary.call.callee),
                            ordinary
                                .call
                                .arguments
                                .iter()
                                .map(|argument| argument.value),
                            pending,
                        )?;
                    }
                    FactState::Known(ReduceByCommitment::TensorSingle) => {
                        let single = candidate
                            .single_reducer
                            .as_ref()
                            .expect("single commitment retains a reducer");
                        let value = match single.value {
                            ReduceBySingleValue::Expression(value)
                            | ReduceBySingleValue::PhasePair { reducer: value, .. } => value,
                        };
                        pending.push(Step::ValuesNext(ValueSequence::new(
                            [candidate.receiver, value],
                            ValueSequenceKind::Inputs,
                        )));
                    }
                    FactState::Known(ReduceByCommitment::TensorPhases) => {
                        let phases = candidate
                            .ordered_phases
                            .as_ref()
                            .expect("phase commitment retains ordered phases");
                        pending.push(Step::ValuesNext(ValueSequence::new(
                            [candidate.receiver]
                                .into_iter()
                                .chain(phases.phases.iter().map(|phase| phase.reducer)),
                            ValueSequenceKind::Inputs,
                        )));
                    }
                    FactState::Poisoned(_) | FactState::Unperformed | FactState::NotApplicable => {
                        self.unperformed = true;
                    }
                }
            }
            ExprKind::Lambda(_) => self.unperformed = true,
            ExprKind::Literal(_)
            | ExprKind::Hole
            | ExprKind::Unit
            | ExprKind::TensorSchema(_)
            | ExprKind::Invalid => {}
        }
        Ok(())
    }

    fn schedule_statement(
        &mut self,
        id: StmtId,
        state: &mut FlowState,
        flow: &mut ExpressionFlow,
        pending: &mut Vec<Step<'hir>>,
    ) -> Result<(), OwnershipAnalysisError> {
        let statement = self
            .body
            .statement(id)
            .ok_or(OwnershipAnalysisError::WrongBodyStatement(id))?;
        *flow = ExpressionFlow::default();
        match statement.kind() {
            StmtKind::Let {
                pattern,
                initializer,
                ..
            } => {
                if let Some(initializer) = initializer {
                    pending.push(Step::Let(*pattern, *initializer));
                    pending.push(Step::Expression(*initializer, Demand::Value, None));
                }
            }
            StmtKind::Assign { target, value } => {
                pending.push(Step::AssignmentTarget(*target, *value));
                if self.expression_local(*target)?.is_some() {
                    state.route = state.route.restrict(
                        self.expression_continues(ExpressionKey::new(self.module, *target), true),
                    );
                } else {
                    pending.push(Step::Expression(*target, Demand::WriteTarget, None));
                }
            }
            StmtKind::Expression(value) => {
                pending.push(Step::DiscardResult);
                pending.push(Step::Expression(*value, Demand::Discard, None));
            }
            StmtKind::Return(value) => {
                pending.push(Step::Transfer(
                    StatementKey::new(self.module, id),
                    statement.origin(),
                    TransferKind::Return,
                ));
                if let Some(value) = value {
                    pending.push(Step::Expression(*value, Demand::Value, None));
                }
            }
            StmtKind::Yield(value) => {
                pending.push(Step::Transfer(
                    StatementKey::new(self.module, id),
                    statement.origin(),
                    TransferKind::Yield,
                ));
                pending.push(Step::Expression(*value, Demand::Value, None));
            }
            StmtKind::While { condition, body } => {
                self.unperformed = true;
                pending.push(Step::ValuesNext(ValueSequence::new(
                    [*condition, *body],
                    ValueSequenceKind::Inputs,
                )));
            }
            StmtKind::For { iterable, body, .. } => {
                self.unperformed = true;
                pending.push(Step::ValuesNext(ValueSequence::new(
                    [*iterable, *body],
                    ValueSequenceKind::Inputs,
                )));
            }
            StmtKind::Break | StmtKind::Continue => {
                self.unperformed = true;
                state.route = Route::Absent;
            }
            StmtKind::Invalid => {}
        }
        Ok(())
    }

    fn schedule_call(
        &self,
        key: ExpressionKey,
        callee: Option<ExprId>,
        arguments: impl IntoIterator<Item = ExprId>,
        pending: &mut Vec<Step<'hir>>,
    ) -> Result<(), OwnershipAnalysisError> {
        let FactState::Known(call) = self.body_types.invocation(key) else {
            pending.push(Step::ValuesNext(ValueSequence::new(
                callee.into_iter().chain(arguments),
                ValueSequenceKind::Unresolved,
            )));
            return Ok(());
        };
        let sequence = ValueSequence {
            remaining: call
                .evaluation_slots()
                .map(|(_, slot)| (slot.expression(), slot.passing()))
                .collect::<Vec<_>>()
                .into_iter(),
            kind: ValueSequenceKind::Call {
                in_flight: Vec::new(),
            },
            handoff: Handoff::Supplied,
        };
        if let InvocationTarget::CallableValue { callee, .. } = call.target() {
            pending.push(Step::CallCallee(sequence, *callee));
            pending.push(Step::Expression(*callee, Demand::Value, None));
        } else {
            pending.push(Step::ValuesNext(sequence));
        }
        Ok(())
    }

    fn schedule_if_branch(
        &self,
        mut frame: IfFrame,
        state: &mut FlowState,
        flow: &mut ExpressionFlow,
        pending: &mut Vec<Step<'hir>>,
    ) {
        for (branch, value) in frame.remaining.by_ref() {
            let Some(value) = value else {
                if matches!(branch, IfBranch::Else) {
                    frame.result.route = frame.result.route.join(frame.input);
                    if state.has_input() {
                        frame.branches.unchanged_path();
                    }
                }
                continue;
            };
            let region = ControlRegionKey::IfBranch {
                owner: frame.owner,
                branch,
            };
            pending.push(Step::IfValue(frame));
            pending.push(Step::Expression(value, Demand::Value, Some(region)));
            return;
        }
        frame.branches.finish(state);
        *flow = frame.result.finish(state);
    }
}
