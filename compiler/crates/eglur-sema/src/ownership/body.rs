mod branches;
mod delivery;
mod provenance;
mod traversal;

use delivery::{Acquisition, Collectors, Handoff, Route, Witness};
use provenance::ValueProvenance;

use std::collections::{BTreeMap, BTreeSet};

use eglur_hir::{
    Body, ConstructorPayload, ExprId, ExprKind, OriginId, PatternId, PatternKind,
    ReduceBySingleValue, StmtId, StmtKind,
};

use crate::body_types::CarrierArm;
use crate::{
    BodyTypes, ControlRegionKey, ControlTransfer, ControlTransferSource, DeclarationSignatures,
    DefId, ExpressionKey, FactState, IfBranch, LocalBindingId, ModuleId, NameResolution,
    NormalContinuation, ReduceByCommitment, ResolutionKey, ResolvedName, SemanticFact,
    StatementKey, TypeKind, TypedOwnershipOperationKind, TypedPlaceKind,
};

use super::analysis::OwnershipAnalysisError;
use super::model::OwnershipCause;
use super::{
    OwnershipAvailability, OwnershipBodyStatus, OwnershipBodySummary, OwnershipFailure,
    OwnershipFailureKind, OwnershipRootFact,
};
use branches::{Alternatives, FlowState, GuardScope, MatchPaths, RecoverableExits};
use eglur_diagnostics::{Poison, PoisonAccumulator};

pub(super) struct OwnershipBodyAnalysis {
    pub(super) fact: SemanticFact<OwnershipBodySummary>,
    // Coverage can poison the body fact even when this pass has independent findings.
    pub(super) findings: Option<OwnershipFindings>,
}

#[derive(Clone, Copy)]
pub(super) struct CoverageRecovery<'a> {
    cause: &'a Poison,
    sites: &'a BTreeMap<ExprId, Poison>,
    extent: RecoveryExtent,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum RecoveryExtent {
    Body,
    WrittenMatches,
}

impl<'a> CoverageRecovery<'a> {
    pub(super) fn new(
        cause: &'a Poison,
        sites: &'a BTreeMap<ExprId, Poison>,
    ) -> Result<Self, OwnershipAnalysisError> {
        let mut coverage = PoisonAccumulator::default();
        for site in sites.values() {
            coverage
                .include(site)
                .map_err(OwnershipAnalysisError::DiagnosticStore)?;
        }
        let extent = if coverage.finish().is_some_and(|all| all.same_roots(cause)) {
            RecoveryExtent::Body
        } else {
            RecoveryExtent::WrittenMatches
        };
        Ok(Self {
            cause,
            sites,
            extent,
        })
    }
}

#[derive(Default)]
pub(super) struct OwnershipFindings {
    pub(super) failures: Vec<OwnershipFailure>,
    pub(super) superseded_coverage: Vec<Poison>,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
struct AvailabilityFact {
    state: OwnershipAvailability,
    first_consume: Option<OriginId>,
}

impl AvailabilityFact {
    const fn owned() -> Self {
        Self {
            state: OwnershipAvailability::Owned,
            first_consume: None,
        }
    }

    fn join(self, other: Self) -> Self {
        Self {
            state: self.state.join(other.state),
            first_consume: match (self.first_consume, other.first_consume) {
                (Some(a), Some(b)) => Some(a.min(b)),
                (a, b) => a.or(b),
            },
        }
    }
}

impl Default for AvailabilityFact {
    fn default() -> Self {
        Self::owned()
    }
}

#[derive(Clone, Debug, Default)]
struct ExpressionFlow {
    handoff: Handoff,
    provenance: ValueProvenance,
}

#[allow(clippy::too_many_arguments)]
pub(super) fn analyze_body(
    owner: DefId,
    module: ModuleId,
    hir: &eglur_hir::HirFile,
    body: &Body,
    root: ExprId,
    parameters: BTreeSet<LocalBindingId>,
    names: &NameResolution,
    signatures: &DeclarationSignatures,
    body_types: &BodyTypes,
    recovery: Option<CoverageRecovery<'_>>,
) -> Result<OwnershipBodyAnalysis, OwnershipAnalysisError> {
    let mut analyzer = BodyAnalyzer {
        owner,
        module,
        hir,
        body,
        names,
        signatures,
        body_types,
        recovery,
        superseded_coverage: Vec::new(),
        roots: BTreeMap::new(),
        tuple_references: BTreeMap::new(),
        locals_by_region: BTreeMap::new(),
        failures: Vec::new(),
        operation_count: 0,
        guard_serial: 0,
        unperformed: false,
        tentative: BTreeSet::new(),
        pending_payloads: Vec::new(),
    };
    if let Some(CoverageRecovery {
        extent: RecoveryExtent::WrittenMatches,
        sites,
        ..
    }) = recovery
    {
        // Other ill-typed expressions cannot establish the state entering these matches.
        for &site in sites.keys() {
            analyzer.visit_expression(site, &mut FlowState::written_only(), None)?;
        }
    } else {
        analyzer.visit_callable(root, parameters)?;
    }
    if let Some(recovery) = recovery {
        return Ok(OwnershipBodyAnalysis {
            fact: SemanticFact::Poisoned(recovery.cause.clone()),
            findings: (!analyzer.unperformed).then_some(OwnershipFindings {
                failures: analyzer.failures,
                superseded_coverage: analyzer.superseded_coverage,
            }),
        });
    }
    let ownership_local_exists = body.patterns().try_fold(
        false,
        |found, (pattern_id, pattern)| -> Result<_, OwnershipAnalysisError> {
            if found {
                return Ok(true);
            }
            match pattern.kind() {
                PatternKind::Binding(_) | PatternKind::Alias { .. } => {}
                PatternKind::Wildcard
                | PatternKind::Literal(_)
                | PatternKind::Unit
                | PatternKind::Group(_)
                | PatternKind::Or(_)
                | PatternKind::Tuple(_)
                | PatternKind::Variant { .. }
                | PatternKind::Struct { .. }
                | PatternKind::Invalid => return Ok(false),
            }
            let Some(binding) = names.body_bindings(module, body.id()).and_then(|bindings| {
                bindings.binding(crate::resolve::PatternBindingSite::Name(pattern_id))
            }) else {
                return Ok(true);
            };
            match body_types.recorded_local(binding) {
                Some(FactState::Known(local)) => {
                    Ok(signatures.types().contains_ownership(local.ty())?)
                }
                Some(FactState::NotApplicable) => Ok(false),
                Some(FactState::Poisoned(_) | FactState::Unperformed) | None => Ok(true),
            }
        },
    )?;
    let ownership_expression_exists = body.expressions().try_fold(
        false,
        |found, (expression, _)| -> Result<_, OwnershipAnalysisError> {
            if found {
                return Ok(true);
            }
            match body_types.recorded_expression(ExpressionKey::new(module, expression)) {
                Some(FactState::Known(expression)) => {
                    Ok(signatures.types().contains_ownership(expression.ty())?)
                }
                Some(FactState::Poisoned(_) | FactState::Unperformed) => Ok(true),
                Some(FactState::NotApplicable) | None => Ok(false),
            }
        },
    )?;
    let ownership_relevant =
        ownership_local_exists || ownership_expression_exists || analyzer.operation_count != 0;
    let unperformed = analyzer.unperformed && ownership_relevant;
    let roots = analyzer
        .roots
        .into_iter()
        .filter_map(|(binding, acquisition)| match acquisition {
            Acquisition::Established(region) => Some(OwnershipRootFact::new(binding, region)),
            Acquisition::Withheld(_) => None,
        });
    Ok(OwnershipBodyAnalysis {
        fact: SemanticFact::Known(OwnershipBodySummary::new(
            if unperformed {
                OwnershipBodyStatus::Unperformed
            } else {
                OwnershipBodyStatus::Checked
            },
            roots,
            analyzer.operation_count,
        )),
        findings: (!unperformed).then_some(OwnershipFindings {
            failures: analyzer.failures,
            superseded_coverage: analyzer.superseded_coverage,
        }),
    })
}

struct BodyAnalyzer<'analysis> {
    owner: DefId,
    module: ModuleId,
    hir: &'analysis eglur_hir::HirFile,
    body: &'analysis Body,
    names: &'analysis NameResolution,
    signatures: &'analysis DeclarationSignatures,
    body_types: &'analysis BodyTypes,
    recovery: Option<CoverageRecovery<'analysis>>,
    superseded_coverage: Vec<Poison>,
    roots: BTreeMap<LocalBindingId, Acquisition>,
    tuple_references: BTreeMap<crate::TypeId, bool>,
    locals_by_region: BTreeMap<ControlRegionKey, BTreeSet<LocalBindingId>>,
    failures: Vec<OwnershipFailure>,
    operation_count: usize,
    guard_serial: usize,
    unperformed: bool,
    tentative: BTreeSet<LocalBindingId>,
    pending_payloads: Vec<(ControlRegionKey, OriginId)>,
}

impl BodyAnalyzer<'_> {
    fn visit_callable(
        &mut self,
        root: ExprId,
        parameters: BTreeSet<LocalBindingId>,
    ) -> Result<(), OwnershipAnalysisError> {
        let mut state = FlowState::default();
        for parameter in parameters {
            self.introduce_root(parameter, Handoff::Supplied, &mut state)?;
        }
        let region = ControlRegionKey::Callable(self.owner);
        self.visit_expression(root, &mut state, Some(region.clone()))?;
        let expression = self
            .body
            .expression(root)
            .ok_or(OwnershipAnalysisError::WrongBodyExpression(root))?;
        if !matches!(expression.kind(), ExprKind::Block { .. }) && state.has_input() {
            self.check_transfer_source(
                &ControlTransferSource::RegionCompletion(region),
                expression.origin(),
                false,
                &mut state,
            );
        }
        Ok(())
    }

    fn poisoned_value(&self, key: ExpressionKey) -> bool {
        self.recovery.is_some() && matches!(self.body_types.expression(key), FactState::Poisoned(_))
    }

    fn visit_ownership_operation(
        &mut self,
        key: ExpressionKey,
        origin: OriginId,
        state: &mut FlowState,
    ) -> Result<ExpressionFlow, OwnershipAnalysisError> {
        let FactState::Known(operation) = self.body_types.ownership_operation(key) else {
            if self.poisoned_value(key) {
                return Ok(ExpressionFlow::default());
            }
            return Err(OwnershipAnalysisError::MissingExpressionType(key));
        };
        self.operation_count += 1;
        let mut flow = ExpressionFlow::default();
        match operation.kind() {
            TypedOwnershipOperationKind::Own => {
                self.consume_source(operation.source(), origin, state);
            }
            TypedOwnershipOperationKind::Move | TypedOwnershipOperationKind::DropOwn => {
                if let Handoff::Withheld(cause) = self.binding_handoff(operation.source()) {
                    if operation.kind() == TypedOwnershipOperationKind::Move {
                        flow.handoff = Handoff::Withheld(cause);
                    }
                } else if !self.reject_tentative_use(operation.source(), origin) {
                    self.consume_root(operation.source(), origin, state);
                }
            }
        }
        Ok(flow)
    }

    fn visit_name(
        &mut self,
        expression: ExprId,
        origin: OriginId,
        consuming: bool,
        state: &mut FlowState,
    ) -> Result<ExpressionFlow, OwnershipAnalysisError> {
        let Some(binding) = self.expression_local(expression)? else {
            return Ok(ExpressionFlow::default());
        };
        let tentative = self.reject_tentative_use(binding, origin);
        self.use_binding(binding, origin, state);
        if consuming && !tentative && self.binding_is_root(binding)? {
            self.failures.push(OwnershipFailure::new(
                self.owner,
                OwnershipFailureKind::TransferRequiresMove,
                origin,
                binding,
                None,
            ));
            self.recover_consumed(binding, origin, state);
        }
        let provenance = if self.binding_contains_reference(binding)? {
            state.alias(binding).cloned().unwrap_or_default()
        } else {
            ValueProvenance::default()
        };
        Ok(ExpressionFlow {
            handoff: self.binding_handoff(binding),
            provenance,
        })
    }

    fn reject_tentative_use(&mut self, binding: LocalBindingId, origin: OriginId) -> bool {
        if !self.tentative.contains(&binding) {
            return false;
        }
        self.failures.push(OwnershipFailure::new(
            self.owner,
            OwnershipFailureKind::GuardConsume,
            origin,
            binding,
            None,
        ));
        true
    }

    fn retain_in_flight(
        &self,
        expression: ExprId,
        provenance: &ValueProvenance,
        in_flight: &mut Vec<(OriginId, BTreeSet<LocalBindingId>)>,
    ) -> Result<(), OwnershipAnalysisError> {
        let roots = provenance.roots();
        if !roots.is_empty() {
            in_flight.push((self.expression_origin(expression)?, roots));
        }
        Ok(())
    }

    fn check_in_flight(
        &mut self,
        in_flight: &[(OriginId, BTreeSet<LocalBindingId>)],
        state: &FlowState,
    ) {
        if !state.has_input() {
            return;
        }
        for (origin, roots) in in_flight {
            self.use_roots(roots, *origin, state);
        }
    }

    fn record_local_region(&mut self, binding: LocalBindingId) {
        if let FactState::Known(local) = self.body_types.local(binding) {
            self.locals_by_region
                .entry(local.region().clone())
                .or_default()
                .insert(binding);
        }
    }

    fn bind_let_pattern(
        &mut self,
        pattern: PatternId,
        flow: &ExpressionFlow,
        state: &mut FlowState,
    ) -> Result<(), OwnershipAnalysisError> {
        let bindings = self
            .names
            .pattern_bindings(self.module, self.body, pattern)?;
        for binding in bindings {
            self.introduce_root(binding, flow.handoff, state)?;
        }
        self.bind_pattern_provenance(pattern, &flow.provenance, state)
    }

    fn bind_pattern_provenance(
        &mut self,
        pattern: PatternId,
        subject: &ValueProvenance,
        state: &mut FlowState,
    ) -> Result<(), OwnershipAnalysisError> {
        if !state.has_input() || subject.is_empty() {
            return Ok(());
        }
        enum Step {
            Visit(PatternId),
            Field(usize, PatternId),
            LeaveField,
        }
        let mut pending = vec![Step::Visit(pattern)];
        let mut path = Vec::new();
        let mut projections: Vec<ValueProvenance> = Vec::new();
        let mut alternatives = None;
        while let Some(step) = pending.pop() {
            let id = match step {
                Step::Visit(id) => id,
                Step::Field(index, id) => {
                    let field = projections.last().unwrap_or(subject).projected(index);
                    projections.push(field);
                    path.push(index);
                    pending.push(Step::LeaveField);
                    id
                }
                Step::LeaveField => {
                    projections.pop();
                    path.pop();
                    continue;
                }
            };
            let provenance = projections.last().unwrap_or(subject);
            let pattern = self
                .body
                .pattern(id)
                .ok_or(OwnershipAnalysisError::WrongBodyPattern(id))?;
            match pattern.kind() {
                PatternKind::Binding(name) | PatternKind::Alias { name, .. } => {
                    let binding = self
                        .names
                        .body_bindings(self.module, self.body.id())
                        .and_then(|bindings| {
                            bindings.binding(crate::resolve::PatternBindingSite::Name(id))
                        })
                        .ok_or(OwnershipAnalysisError::MissingLocalOrigin {
                            module: self.module,
                            body: self.body.id(),
                            origin: name.origin(),
                        })?;
                    if let PatternKind::Alias { pattern, .. } = pattern.kind() {
                        pending.push(Step::Visit(*pattern));
                    }
                    if self.binding_contains_reference(binding)? {
                        if let Some(paths) = &mut alternatives {
                            // Alternatives share a local, not necessarily its source.
                            // Only an identical projection establishes one origin
                            // without knowing which alternative was selected.
                            match BTreeMap::entry(paths, binding) {
                                std::collections::btree_map::Entry::Occupied(previous) => {
                                    if previous.get() != &path {
                                        self.unperformed = true;
                                    }
                                    continue;
                                }
                                std::collections::btree_map::Entry::Vacant(slot) => {
                                    slot.insert(path.clone());
                                }
                            }
                        }
                        self.record_local_region(binding);
                        state.set_alias(binding, provenance.clone());
                    }
                }
                PatternKind::Group(inner) => pending.push(Step::Visit(*inner)),
                PatternKind::Or(patterns) => {
                    alternatives.get_or_insert_with(BTreeMap::new);
                    pending.extend(patterns.iter().rev().copied().map(Step::Visit));
                }
                PatternKind::Tuple(elements) => {
                    for (index, element) in elements.iter().enumerate().rev() {
                        if let eglur_hir::PatternElement::Pattern(inner) = element {
                            pending.push(Step::Field(index, *inner));
                        }
                    }
                }
                PatternKind::Wildcard | PatternKind::Unit | PatternKind::Literal(_) => {}
                PatternKind::Struct { .. } | PatternKind::Variant { .. } | PatternKind::Invalid => {
                    self.unperformed |= !provenance.is_empty()
                }
            }
        }
        Ok(())
    }

    fn introduce_root(
        &mut self,
        binding: LocalBindingId,
        handoff: Handoff,
        state: &mut FlowState,
    ) -> Result<(), OwnershipAnalysisError> {
        if !state.has_input() || !self.binding_is_root(binding)? {
            return Ok(());
        }
        let FactState::Known(local) = self.body_types.local(binding) else {
            return Err(OwnershipAnalysisError::MissingLocalType(binding));
        };
        let acquisition = match handoff {
            Handoff::Supplied => {
                self.record_local_region(binding);
                state.set_availability(binding, AvailabilityFact::owned());
                Acquisition::Established(local.region().clone())
            }
            Handoff::Withheld(cause) => Acquisition::Withheld(cause),
        };
        if self.roots.insert(binding, acquisition).is_some() {
            return Err(OwnershipAnalysisError::DuplicateFact);
        }
        Ok(())
    }

    fn binding_handoff(&self, binding: LocalBindingId) -> Handoff {
        match self.roots.get(&binding) {
            Some(Acquisition::Withheld(cause)) => Handoff::Withheld(*cause),
            Some(Acquisition::Established(_)) | None => Handoff::Supplied,
        }
    }

    fn consume_root(&mut self, binding: LocalBindingId, origin: OriginId, state: &mut FlowState) {
        if !state.has_input() {
            return;
        }
        self.record_local_region(binding);
        let mut fact = state.availability(binding);
        match fact.state {
            OwnershipAvailability::Owned => {
                fact.state = OwnershipAvailability::Consumed;
                fact.first_consume = Some(origin);
            }
            OwnershipAvailability::Consumed | OwnershipAvailability::MaybeConsumed => {
                let related = fact.first_consume;
                fact.state = OwnershipAvailability::Consumed;
                self.failures.push(OwnershipFailure::new(
                    self.owner,
                    OwnershipFailureKind::DoubleMove,
                    origin,
                    binding,
                    related,
                ));
            }
        }
        state.set_availability(binding, fact);
    }

    fn consume_source(&mut self, binding: LocalBindingId, origin: OriginId, state: &mut FlowState) {
        if !state.has_input() {
            return;
        }
        self.record_local_region(binding);
        let mut fact = state.availability(binding);
        if fact.state == OwnershipAvailability::Owned {
            fact.state = OwnershipAvailability::Consumed;
            fact.first_consume = Some(origin);
            state.set_availability(binding, fact);
            return;
        }
        self.failures.push(OwnershipFailure::new(
            self.owner,
            OwnershipFailureKind::UseAfterDischarge,
            origin,
            binding,
            fact.first_consume,
        ));
        fact.state = OwnershipAvailability::Consumed;
        state.set_availability(binding, fact);
    }

    fn use_binding(&mut self, binding: LocalBindingId, origin: OriginId, state: &FlowState) {
        if !state.has_input() || self.binding_handoff(binding) != Handoff::Supplied {
            return;
        }
        let fact = state.availability(binding);
        if fact.state != OwnershipAvailability::Owned {
            self.failures.push(OwnershipFailure::new(
                self.owner,
                OwnershipFailureKind::UseAfterDischarge,
                origin,
                binding,
                fact.first_consume,
            ));
        }
        if let Some(provenance) = state.alias(binding) {
            self.use_roots(&provenance.roots(), origin, state);
        }
    }

    fn use_roots(&mut self, roots: &BTreeSet<LocalBindingId>, origin: OriginId, state: &FlowState) {
        if !state.has_input() {
            return;
        }
        for &root in roots {
            if self.binding_handoff(root) != Handoff::Supplied {
                continue;
            }
            let fact = state.availability(root);
            if fact.state != OwnershipAvailability::Owned {
                self.failures.push(OwnershipFailure::new(
                    self.owner,
                    OwnershipFailureKind::UseAfterDischarge,
                    origin,
                    root,
                    fact.first_consume,
                ));
            }
        }
    }

    fn recover_consumed(
        &mut self,
        binding: LocalBindingId,
        origin: OriginId,
        state: &mut FlowState,
    ) {
        if !state.has_input() || self.binding_handoff(binding) != Handoff::Supplied {
            return;
        }
        self.record_local_region(binding);
        let mut fact = state.availability(binding);
        if fact.state == OwnershipAvailability::Owned {
            fact.first_consume = Some(origin);
        }
        fact.state = OwnershipAvailability::Consumed;
        state.set_availability(binding, fact);
    }

    fn named_root(
        &self,
        mut expression: ExprId,
    ) -> Result<Option<LocalBindingId>, OwnershipAnalysisError> {
        loop {
            let value = self
                .body
                .expression(expression)
                .ok_or(OwnershipAnalysisError::WrongBodyExpression(expression))?;
            if let ExprKind::Group(inner) = value.kind() {
                expression = *inner;
                continue;
            }
            if !matches!(value.kind(), ExprKind::Name(_)) {
                return Ok(None);
            }
            let Some(binding) = self.expression_local(expression)? else {
                return Ok(None);
            };
            return self
                .binding_is_root(binding)
                .map(|is_root| is_root.then_some(binding));
        }
    }

    fn tentative_place(
        &self,
        expression: ExprId,
    ) -> Result<Option<LocalBindingId>, OwnershipAnalysisError> {
        if self.tentative.is_empty() {
            return Ok(None);
        }
        Ok(self
            .named_root(expression)?
            .filter(|id| self.tentative.contains(id)))
    }

    fn check_transfer_source(
        &mut self,
        source: &ControlTransferSource,
        origin: OriginId,
        closing_delimiter: bool,
        state: &mut FlowState,
    ) {
        if !state.has_input() {
            return;
        }
        let body_types = self.body_types;
        for transfer in body_types.transfers_from(source) {
            for binding in self.check_exit_obligations(transfer, origin, closing_delimiter, state) {
                state.end_binding(binding);
            }
        }
    }

    fn check_exit_obligations(
        &mut self,
        transfer: &ControlTransfer,
        origin: OriginId,
        closing_delimiter: bool,
        state: &FlowState,
    ) -> BTreeSet<LocalBindingId> {
        // Region order must not replace binding order when several regions exit.
        let mut bindings = BTreeSet::new();
        let pending = self
            .pending_payloads
            .last()
            .filter(|_| !matches!(transfer.kind(), crate::ControlTransferKind::MatchGuardFalse));
        for region in transfer.exited_regions() {
            if let Some(locals) = self.locals_by_region.get(region) {
                bindings.extend(locals.iter().copied());
            }
            // An edge leaving any pending payload necessarily leaves the innermost one.
            if let Some((guard, scrutinee)) = pending
                && guard == region
            {
                self.failures.push(OwnershipFailure::at(
                    self.owner,
                    origin,
                    OwnershipCause::PendingMatchExit {
                        scrutinee: *scrutinee,
                    },
                ));
            }
        }
        for &binding in &bindings {
            let fact = state.availability(binding);
            if matches!(self.roots.get(&binding), Some(Acquisition::Established(_)))
                && fact.state != OwnershipAvailability::Consumed
            {
                let failure = OwnershipFailure::new(
                    self.owner,
                    OwnershipFailureKind::PathUnbalanced,
                    origin,
                    binding,
                    fact.first_consume,
                );
                self.failures.push(if closing_delimiter {
                    failure.at_closing_delimiter()
                } else {
                    failure
                });
                // All failures on this edge have the same span and code.
                // Binding order selects the first witness.
                break;
            }
        }
        bindings
    }

    fn place_provenance(
        &self,
        mut expression: ExprId,
        state: &FlowState,
    ) -> Result<ValueProvenance, OwnershipAnalysisError> {
        loop {
            let key = ExpressionKey::new(self.module, expression);
            let FactState::Known(typed) = self.body_types.expression(key) else {
                return Ok(ValueProvenance::default());
            };
            let Some(place) = typed.place() else {
                return Ok(ValueProvenance::default());
            };
            match place.kind() {
                TypedPlaceKind::Local(binding) if self.binding_is_reference(*binding)? => {
                    return Ok(state
                        .alias(*binding)
                        .map(ValueProvenance::borrowed)
                        .unwrap_or_default());
                }
                TypedPlaceKind::Local(binding) => {
                    return Ok(ValueProvenance::direct(BTreeSet::from([*binding])));
                }
                TypedPlaceKind::StoredField { receiver, .. }
                | TypedPlaceKind::TupleElement { receiver, .. } => expression = *receiver,
                TypedPlaceKind::Dereference { reference } => expression = *reference,
            }
        }
    }

    fn expression_local(
        &self,
        expression: ExprId,
    ) -> Result<Option<LocalBindingId>, OwnershipAnalysisError> {
        let key = ExpressionKey::new(self.module, expression);
        let FactState::Known(typed) = self.body_types.expression(key) else {
            return Ok(None);
        };
        Ok(match typed.place().map(crate::TypedPlace::kind) {
            Some(TypedPlaceKind::Local(binding)) => Some(*binding),
            _ => None,
        })
    }

    fn expression_continues(&self, key: ExpressionKey, fallback: bool) -> bool {
        match self.body_types.expression(key) {
            FactState::Known(typed) => typed.normal_continuation() == NormalContinuation::Present,
            FactState::Poisoned(_) | FactState::Unperformed | FactState::NotApplicable => fallback,
        }
    }

    fn expression_origin(&self, expression: ExprId) -> Result<OriginId, OwnershipAnalysisError> {
        self.body
            .expression(expression)
            .map(eglur_hir::Expr::origin)
            .ok_or(OwnershipAnalysisError::WrongBodyExpression(expression))
    }

    fn binding_is_root(&self, binding: LocalBindingId) -> Result<bool, OwnershipAnalysisError> {
        let FactState::Known(local) = self.body_types.local(binding) else {
            return Err(OwnershipAnalysisError::MissingLocalType(binding));
        };
        Ok(self
            .signatures
            .types()
            .ownership_root(local.ty())?
            .is_some())
    }

    fn binding_is_reference(
        &self,
        binding: LocalBindingId,
    ) -> Result<bool, OwnershipAnalysisError> {
        let FactState::Known(local) = self.body_types.local(binding) else {
            return Err(OwnershipAnalysisError::MissingLocalType(binding));
        };
        Ok(matches!(
            self.signatures.types().kind(local.ty())?,
            TypeKind::Reference { .. }
        ))
    }

    fn binding_contains_reference(
        &mut self,
        binding: LocalBindingId,
    ) -> Result<bool, OwnershipAnalysisError> {
        let FactState::Known(local) = self.body_types.local(binding) else {
            return Err(OwnershipAnalysisError::MissingLocalType(binding));
        };
        self.value_carries_reference(local.ty())
    }

    // Only a reference or a local tuple of such values can carry a borrow.
    // A reference in a function signature, for example, is not a captured value.
    fn value_carries_reference(
        &mut self,
        mut ty: crate::TypeId,
    ) -> Result<bool, OwnershipAnalysisError> {
        let types = self.signatures.types();
        let mut parents = Vec::new();
        loop {
            let present = match types.kind(ty)? {
                TypeKind::Reference { .. } => true,
                TypeKind::Tuple(fields) => match self.tuple_references.get(&ty) {
                    Some(&present) => present,
                    None => {
                        if let Some((&first, rest)) = fields.split_first() {
                            parents.push((ty, rest));
                            ty = first;
                            continue;
                        }
                        false
                    }
                },
                _ => false,
            };
            loop {
                let Some((parent, rest)) = parents.pop() else {
                    return Ok(present);
                };
                if !present && let Some((&next, rest)) = rest.split_first() {
                    parents.push((parent, rest));
                    ty = next;
                    break;
                }
                self.tuple_references.insert(parent, present);
            }
        }
    }
}
