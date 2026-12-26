use super::calls::ArgumentBinding;
use super::inherent::InherentMethodTemplate;
use super::invocation::{InvocationContinuation, InvocationFrame, InvocationPlan};
use super::*;

#[cfg(test)]
mod poison_tests;

struct DispatchRequest {
    expression: ExprId,
    origin: OriginId,
    call: CallExpr,
    ty: CallTypingRequest,
}

pub(super) struct QualifiedMemberCallRequest<'a> {
    pub(super) expression: ExprId,
    pub(super) origin: OriginId,
    pub(super) call: &'a CallExpr,
    pub(super) ty: CallTypingRequest,
    pub(super) member: &'a Name,
    pub(super) owner: CanonicalTarget,
    pub(super) owner_origin: OriginId,
}

pub(super) enum DispatchContinuation {
    Receiver(Box<MethodReceiverFrame>),
    Argument {
        frame: Box<DispatchArgumentsFrame>,
        argument: ExprId,
    },
}

impl DispatchContinuation {
    pub(super) fn analysis_work(&self) -> Option<&crate::AnalysisRootTicket> {
        match self {
            Self::Receiver(frame) => frame.request.ty.selection.as_ref(),
            Self::Argument { frame, .. } => frame.request.ty.selection.as_ref(),
        }
    }
}

pub(super) struct MethodReceiverFrame {
    request: DispatchRequest,
    receiver: ExprId,
    member: Name,
}

pub(super) struct DispatchArgumentsFrame {
    request: DispatchRequest,
    selection: DispatchSelection,
    next: usize,
    typed: BTreeMap<ExprId, TypedExpression>,
    normal_continuation: NormalContinuation,
    poison: PendingPoison,
    unperformed: bool,
}

enum DispatchSelection {
    Method(MethodSelection),
    Overload(DispatchCandidates<CallableSignature>),
    QualifiedTrait {
        owner: CanonicalTarget,
        member: Name,
        candidates: DispatchCandidates<CallableSignature>,
    },
    QualifiedConcrete {
        owner: QualifiedMethodOwner,
        member: Name,
        candidates: DispatchCandidates<InherentMethodTemplate>,
    },
}

struct MethodSelection {
    receiver: ExprId,
    member: Name,
    value: TypedExpression,
    candidates: Vec<MethodCandidate>,
    trait_tier: bool,
}

struct DispatchCandidates<T> {
    all: Vec<T>,
    first: FirstBinding,
}

struct FirstBinding {
    index: usize,
    binding: ArgumentBinding,
}

impl FirstBinding {
    fn resume<'a, T: 'a>(
        self,
        candidates: impl Iterator<Item = T> + 'a,
        arguments: &'a [CallArgument],
        signature: fn(&T) -> &CallableSignature,
    ) -> impl Iterator<Item = (T, ArgumentBinding)> + 'a {
        let mut candidates = candidates.skip(self.index);
        let first = candidates
            .next()
            .expect("the first bound candidate is present");
        std::iter::once((first, self.binding)).chain(candidates.filter_map(move |candidate| {
            let binding =
                ArgumentBinding::for_candidate(signature(&candidate).parameters(), arguments)?;
            Some((candidate, binding))
        }))
    }
}

enum Applicable<T, B> {
    None,
    One(T, B),
    Ambiguous(Vec<T>),
}

impl<T, B> Applicable<T, B> {
    fn include(self, candidate: T, binding: impl FnOnce() -> B) -> Self {
        match self {
            Self::None => Self::One(candidate, binding()),
            Self::One(first, _) => Self::Ambiguous(vec![first, candidate]),
            Self::Ambiguous(mut all) => {
                all.push(candidate);
                Self::Ambiguous(all)
            }
        }
    }
}

impl DispatchArgumentsFrame {
    fn new(
        request: DispatchRequest,
        selection: DispatchSelection,
        normal_continuation: NormalContinuation,
    ) -> Self {
        Self {
            request,
            selection,
            next: 0,
            typed: BTreeMap::new(),
            normal_continuation,
            poison: PendingPoison::default(),
            unperformed: false,
        }
    }
}

impl<'input, 'hir, 'support> BodyChecker<'input, 'hir, 'support> {
    fn bind_candidates<T>(
        &mut self,
        source: &SemanticSource<'_>,
        origin: OriginId,
        call: &CallExpr,
        all: Vec<T>,
        signature: fn(&T) -> &CallableSignature,
    ) -> Result<Outcome<DispatchCandidates<T>>, BodyFlow> {
        // Shape errors precede argument typing. One successful binding is enough
        // to start it; the rest can be checked as selection consumes them.
        let mut candidates = all.iter().map(signature).enumerate();
        let (_, callable) = candidates
            .next()
            .ok_or(BodyTypingError::EmptyDeclarationSet)?;
        let first = match ArgumentBinding::bind(callable.parameters(), &call.arguments) {
            Ok(binding) => FirstBinding { index: 0, binding },
            Err(error) => {
                let Some(first) = candidates.find_map(|(index, other)| {
                    ArgumentBinding::for_candidate(other.parameters(), &call.arguments)
                        .map(|binding| FirstBinding { index, binding })
                }) else {
                    return self
                        .call_binding_error(source, origin, callable, call, error)
                        .map(Outcome::Poisoned);
                };
                first
            }
        };
        Ok(Outcome::Known(DispatchCandidates { all, first }))
    }

    pub(super) fn prepare_qualified_member_call(
        &mut self,
        context: BodyContext<'_, '_>,
        request: QualifiedMemberCallRequest<'_>,
    ) -> Result<InvocationPlan, BodyFlow> {
        let source = context.source;
        if !request.member.is_valid() {
            return Ok(InvocationPlan::Complete(Outcome::Poisoned(
                source
                    .invalid_poison(request.member.origin())
                    .cloned()
                    .ok_or(BodyTypingError::MissingOriginSpan {
                        file: source.file(),
                        origin: request.member.origin(),
                    })?,
            )));
        }
        let owner =
            match self.qualified_method_owner(source, request.owner_origin, &request.owner)? {
                Outcome::Known(owner) => owner,
                outcome => return Ok(InvocationPlan::Complete(outcome.map(|_| unreachable!()))),
            };
        let concrete = if matches!(
            owner.target,
            CanonicalTarget::Primitive(_) | CanonicalTarget::Intrinsic(_)
        ) {
            true
        } else {
            match self.signatures.declaration(&owner.target) {
                FactState::Known(DeclarationSignature::Trait { .. }) => false,
                FactState::Known(DeclarationSignature::Struct { .. }) => true,
                FactState::Known(
                    DeclarationSignature::Nominal { .. } | DeclarationSignature::Enum { .. },
                ) if matches!(&owner.target, CanonicalTarget::External(_)) => true,
                FactState::Known(_) | FactState::NotApplicable => {
                    return self
                        .method_not_found(source, request.member)
                        .map(InvocationPlan::Complete);
                }
                FactState::Poisoned(poison) => {
                    return Ok(InvocationPlan::Complete(Outcome::Poisoned(poison.clone())));
                }
                FactState::Unperformed => {
                    return Ok(InvocationPlan::Complete(Outcome::Unperformed));
                }
            }
        };
        if !self.recorder.require(
            CompileCapability::Typecheck(TypecheckCapability::ResolveMethods),
            SemanticLocation::origin(source.file(), request.member.origin()),
        ) {
            return Ok(InvocationPlan::Complete(Outcome::Unperformed));
        }

        let name =
            NameKey::from_hir(request.member).expect("valid method name has canonical spelling");
        if concrete {
            return self.prepare_qualified_inherent_call(context, request, owner, &name);
        }
        let dispatch_site =
            MethodDispatchSite::Invocation(ExpressionKey::new(context.module, request.expression));
        self.prepare_dispatch_work(dispatch_site)?;
        #[cfg(test)]
        work::tests::proof_attachment::before_dispatch_preparation(dispatch_site);
        let methods = self
            .signatures
            .trait_methods(&owner.target)
            .iter()
            .filter(|method| method.name() == &name)
            .map(|method| method.declaration().clone())
            .collect::<Vec<_>>();
        if methods.is_empty() {
            return self
                .method_not_found(source, request.member)
                .map(InvocationPlan::Complete);
        }
        let mut candidates = Vec::with_capacity(methods.len());
        for method in methods {
            let callable = match self.signatures.declaration(&method) {
                FactState::Known(DeclarationSignature::Callable(id)) => self
                    .signatures
                    .callable(*id)
                    .cloned()
                    .ok_or(BodyTypingError::UnknownCallable(*id))?,
                FactState::Poisoned(poison) => {
                    return Ok(InvocationPlan::Complete(Outcome::Poisoned(poison.clone())));
                }
                FactState::Unperformed => {
                    return Ok(InvocationPlan::Complete(Outcome::Unperformed));
                }
                _ => continue,
            };
            candidates.push(callable);
        }
        let candidates =
            match self.bind_candidates(source, request.origin, request.call, candidates, |c| c)? {
                Outcome::Known(candidates) => candidates,
                outcome => return Ok(InvocationPlan::Complete(outcome.map(|_| unreachable!()))),
            };

        self.advance_dispatch_arguments(
            context,
            Box::new(DispatchArgumentsFrame::new(
                DispatchRequest {
                    expression: request.expression,
                    origin: request.origin,
                    call: request.call.clone(),
                    ty: request.ty,
                },
                DispatchSelection::QualifiedTrait {
                    owner: owner.target,
                    member: request.member.clone(),
                    candidates,
                },
                NormalContinuation::Present,
            )),
        )
    }

    fn prepare_qualified_inherent_call(
        &mut self,
        context: BodyContext<'_, '_>,
        request: QualifiedMemberCallRequest<'_>,
        owner: QualifiedMethodOwner,
        name: &NameKey,
    ) -> Result<InvocationPlan, BodyFlow> {
        let source = context.source;
        let family =
            match self.inherent_method_family(source, request.origin, &owner.target, name)? {
                Outcome::Known(Some(family)) => family,
                Outcome::Known(None) => {
                    return self
                        .method_not_found(source, request.member)
                        .map(InvocationPlan::Complete);
                }
                outcome => return Ok(InvocationPlan::Complete(outcome.map(|_| unreachable!()))),
            };
        if self.inaccessible_inherent_family(context.module, &family)? {
            return self
                .type_error(
                    source,
                    request.member.origin(),
                    "VISIBILITY_VIOLATION",
                    "visibility violation: inherent method family is private",
                    BTreeMap::new(),
                )
                .map(Outcome::Poisoned)
                .map(InvocationPlan::Complete);
        }
        let templates = match self.inherent_family_templates(&family)? {
            Outcome::Known(templates) => templates,
            outcome => return Ok(InvocationPlan::Complete(outcome.map(|_| unreachable!()))),
        };
        let candidates = match self.bind_candidates(
            source,
            request.origin,
            request.call,
            templates,
            InherentMethodTemplate::callable,
        )? {
            Outcome::Known(candidates) => candidates,
            outcome => return Ok(InvocationPlan::Complete(outcome.map(|_| unreachable!()))),
        };
        self.advance_dispatch_arguments(
            context,
            Box::new(DispatchArgumentsFrame::new(
                DispatchRequest {
                    expression: request.expression,
                    origin: request.origin,
                    call: request.call.clone(),
                    ty: request.ty,
                },
                DispatchSelection::QualifiedConcrete {
                    owner,
                    member: request.member.clone(),
                    candidates,
                },
                NormalContinuation::Present,
            )),
        )
    }

    pub(super) fn prepare_method_call(
        &mut self,
        context: BodyContext<'_, '_>,
        request: MethodCallRequest<'_>,
    ) -> Result<InvocationPlan, BodyFlow> {
        let source = context.source;
        let member = request.member;
        if !member.is_valid() {
            return Ok(InvocationPlan::Complete(Outcome::Poisoned(
                source.invalid_poison(member.origin()).cloned().ok_or(
                    BodyTypingError::MissingOriginSpan {
                        file: source.file(),
                        origin: member.origin(),
                    },
                )?,
            )));
        }
        if !self.recorder.require(
            CompileCapability::Typecheck(TypecheckCapability::ResolveMethods),
            SemanticLocation::origin(source.file(), member.origin()),
        ) {
            return Ok(InvocationPlan::Complete(Outcome::Unperformed));
        }

        Ok(InvocationPlan::Expression {
            expression: request.receiver,
            request: TypeRequest::definitive(None).with_work(request.ty.selection.clone()),
            path: NormalContinuation::Present,
            continuation: InvocationContinuation::Dispatch(DispatchContinuation::Receiver(
                Box::new(MethodReceiverFrame {
                    request: DispatchRequest {
                        expression: request.expression,
                        origin: request.origin,
                        call: request.call.clone(),
                        ty: request.ty,
                    },
                    receiver: request.receiver,
                    member: member.clone(),
                }),
            )),
        })
    }

    fn resume_method_receiver(
        &mut self,
        context: BodyContext<'_, '_>,
        frame: MethodReceiverFrame,
        outcome: Outcome<TypedExpression>,
    ) -> Result<InvocationPlan, BodyFlow> {
        let Outcome::Known(value) = outcome else {
            return Ok(InvocationPlan::Complete(outcome));
        };
        let BodyContext { module, source, .. } = context;
        let subject = self.method_subject(value.ty)?;
        let name =
            NameKey::from_hir(&frame.member).expect("valid method name has canonical spelling");
        let family =
            match self.receiver_inherent_family(source, frame.request.origin, subject, &name)? {
                Outcome::Known(family) => family,
                outcome => return Ok(InvocationPlan::Complete(outcome.map(|_| unreachable!()))),
            };
        let (trait_tier, candidates) = match family {
            None => {
                let dispatch_site = MethodDispatchSite::Invocation(ExpressionKey::new(
                    module,
                    frame.request.expression,
                ));
                self.prepare_dispatch_work(dispatch_site)?;
                #[cfg(test)]
                work::tests::proof_attachment::before_dispatch_preparation(dispatch_site);
                let candidates = match self.trait_method_candidates(
                    module,
                    source,
                    frame.request.origin,
                    subject,
                    &name,
                )? {
                    Outcome::Known(candidates) => candidates,
                    outcome => {
                        return Ok(InvocationPlan::Complete(outcome.map(|_| unreachable!())));
                    }
                };
                (true, candidates)
            }
            Some(family) => {
                if self.inaccessible_inherent_family(module, &family)? {
                    return self
                        .type_error(
                            source,
                            frame.member.origin(),
                            "VISIBILITY_VIOLATION",
                            "visibility violation: inherent method family is private",
                            BTreeMap::new(),
                        )
                        .map(Outcome::Poisoned)
                        .map(InvocationPlan::Complete);
                }
                let templates = match self.inherent_family_templates(&family)? {
                    Outcome::Known(templates) => templates,
                    outcome => {
                        return Ok(InvocationPlan::Complete(outcome.map(|_| unreachable!())));
                    }
                };
                let mut candidates = Vec::new();
                for template in templates
                    .into_iter()
                    .filter(InherentMethodTemplate::has_receiver)
                {
                    match self.inherent_template_candidate(template, Some(subject))? {
                        Outcome::Known(Some(candidate)) => candidates.push(candidate),
                        Outcome::Known(None) => {}
                        outcome => {
                            return Ok(InvocationPlan::Complete(outcome.map(|_| unreachable!())));
                        }
                    }
                }
                (false, candidates)
            }
        };
        if candidates.is_empty() {
            return self
                .method_not_found(source, &frame.member)
                .map(InvocationPlan::Complete);
        }

        let normal_continuation = value.normal_continuation;
        self.advance_dispatch_arguments(
            context,
            Box::new(DispatchArgumentsFrame::new(
                frame.request,
                DispatchSelection::Method(MethodSelection {
                    receiver: frame.receiver,
                    member: frame.member,
                    value,
                    candidates,
                    trait_tier,
                }),
                normal_continuation,
            )),
        )
    }

    pub(super) fn prepare_overloaded_call(
        &mut self,
        context: BodyContext<'_, '_>,
        expression: ExprId,
        origin: OriginId,
        call: &CallExpr,
        request: CallTypingRequest,
        targets: &[CanonicalTarget],
    ) -> Result<InvocationPlan, BodyFlow> {
        let source = context.source;
        if !self.recorder.require(
            CompileCapability::Typecheck(TypecheckCapability::ResolveOverloads),
            SemanticLocation::origin(source.file(), origin),
        ) {
            return Ok(InvocationPlan::Complete(Outcome::Unperformed));
        }

        let mut candidates = Vec::with_capacity(targets.len());
        let mut poison = PendingPoison::default();
        let mut unperformed = false;
        for target in targets {
            match self.signatures.declaration(target) {
                FactState::Known(DeclarationSignature::Callable(callable)) => {
                    let callable = self
                        .signatures
                        .callable(*callable)
                        .cloned()
                        .ok_or(BodyTypingError::UnknownCallable(*callable))?;
                    candidates.push(callable);
                }
                FactState::Poisoned(found) => {
                    let found = found.clone();
                    poison.include(&found)?;
                }
                FactState::Unperformed => unperformed = true,
                FactState::Known(_) | FactState::NotApplicable => {
                    return Ok(InvocationPlan::Complete(self.unsupported(
                        TypecheckCapability::CheckClosures,
                        source,
                        origin,
                    )));
                }
            }
        }
        if let Some(poison) = poison.take() {
            return Ok(InvocationPlan::Complete(Outcome::Poisoned(poison)));
        }
        if unperformed {
            return Ok(InvocationPlan::Complete(Outcome::Unperformed));
        }

        let candidates = match self.bind_candidates(source, origin, call, candidates, |c| c)? {
            Outcome::Known(candidates) => candidates,
            outcome => return Ok(InvocationPlan::Complete(outcome.map(|_| unreachable!()))),
        };

        self.advance_dispatch_arguments(
            context,
            Box::new(DispatchArgumentsFrame::new(
                DispatchRequest {
                    expression,
                    origin,
                    call: call.clone(),
                    ty: request,
                },
                DispatchSelection::Overload(candidates),
                NormalContinuation::Present,
            )),
        )
    }

    fn advance_dispatch_arguments(
        &mut self,
        context: BodyContext<'_, '_>,
        mut frame: Box<DispatchArgumentsFrame>,
    ) -> Result<InvocationPlan, BodyFlow> {
        if let Some(argument) = frame.request.call.arguments.get(frame.next) {
            let custody = ExpectationCustody::call_argument(frame.request.ty.original, frame.next);
            let argument = argument.value;
            frame.next += 1;
            return Ok(InvocationPlan::Expression {
                expression: argument,
                request: TypeRequest::definitive(None)
                    .with_custody(custody)
                    .with_work(
                        matches!(custody, ExpectationCustody::Caller)
                            .then(|| frame.request.ty.selection.clone())
                            .flatten(),
                    ),
                path: frame.normal_continuation,
                continuation: InvocationContinuation::Dispatch(DispatchContinuation::Argument {
                    frame,
                    argument,
                }),
            });
        }
        if let Some(poison) = frame.poison.take() {
            return Ok(InvocationPlan::Complete(Outcome::Poisoned(poison)));
        }
        if frame.unperformed {
            return Ok(InvocationPlan::Complete(Outcome::Unperformed));
        }

        match frame.selection {
            DispatchSelection::Method(selection) => {
                self.select_method(context, frame.request, selection, frame.typed)
            }
            DispatchSelection::Overload(candidates) => {
                self.select_overload(context, frame.request, candidates, frame.typed)
            }
            DispatchSelection::QualifiedTrait {
                owner,
                member,
                candidates,
            } => self.select_qualified_trait(
                context,
                frame.request,
                &owner,
                &member,
                candidates,
                frame.typed,
            ),
            DispatchSelection::QualifiedConcrete {
                owner,
                member,
                candidates,
            } => self.select_qualified_concrete(
                context,
                frame.request,
                &owner,
                &member,
                candidates,
                frame.typed,
            ),
        }
    }

    pub(super) fn resume_dispatch(
        &mut self,
        context: BodyContext<'_, '_>,
        continuation: DispatchContinuation,
        outcome: Outcome<TypedExpression>,
    ) -> Result<InvocationPlan, BodyFlow> {
        match continuation {
            DispatchContinuation::Receiver(frame) => {
                self.resume_method_receiver(context, *frame, outcome)
            }
            DispatchContinuation::Argument {
                mut frame,
                argument,
            } => {
                match outcome {
                    Outcome::Known(value) => {
                        frame.normal_continuation =
                            frame.normal_continuation.strict(value.normal_continuation);
                        frame.typed.insert(argument, value);
                    }
                    Outcome::Poisoned(found) => frame.poison.include(&found)?,
                    Outcome::Unperformed | Outcome::NotApplicable => frame.unperformed = true,
                    Outcome::Deferred => return Ok(InvocationPlan::Complete(Outcome::Deferred)),
                }
                self.advance_dispatch_arguments(context, frame)
            }
        }
    }

    fn select_method(
        &mut self,
        context: BodyContext<'_, '_>,
        request: DispatchRequest,
        selection: MethodSelection,
        typed_arguments: BTreeMap<ExprId, TypedExpression>,
    ) -> Result<InvocationPlan, BodyFlow> {
        let source = context.source;
        let call = &request.call;
        let explicit = match self.resolve_explicit_method_arguments(source, &call.type_arguments)? {
            Outcome::Known(arguments) => arguments,
            outcome => return Ok(InvocationPlan::Complete(outcome.map(|_| unreachable!()))),
        };
        if !explicit.is_empty()
            && !selection
                .candidates
                .iter()
                .any(|candidate| candidate.explicit_parameters.len() == explicit.len())
        {
            return self
                .type_argument_inference_failure(source, request.origin)
                .map(InvocationPlan::Complete);
        }
        let mut applicable = Applicable::None;
        for candidate in selection.candidates {
            let Some(parameters) = candidate.callable.parameters().get(1..) else {
                continue;
            };
            let Some(bindings) = ArgumentBinding::for_candidate(parameters, &call.arguments) else {
                continue;
            };
            if !explicit.is_empty() && explicit.len() != candidate.explicit_parameters.len() {
                continue;
            }
            let Some((receiver_ty, passing)) =
                self.adjusted_method_receiver(&candidate.callable, &selection.value)?
            else {
                continue;
            };
            let mut actual = Vec::with_capacity(candidate.callable.parameters().len());
            actual.push(receiver_ty);
            actual.extend(
                bindings
                    .indices()
                    .map(|argument| typed_arguments[&call.arguments[argument].value].ty),
            );
            let mut replacements = candidate.preset_replacements.clone();
            replacements.extend(
                candidate
                    .explicit_parameters
                    .iter()
                    .cloned()
                    .zip(explicit.iter().copied()),
            );
            if exact_parameter_match(
                self.signatures.types_mut(),
                &candidate.callable,
                &actual,
                &mut replacements,
            )? {
                applicable = applicable.include(candidate, || (bindings, passing));
            }
        }

        match applicable {
            Applicable::None => self
                .method_not_found(source, &selection.member)
                .map(InvocationPlan::Complete),
            Applicable::One(candidate, (binding, passing)) => self.prepare_selected_method(
                context,
                request,
                &selection.member,
                candidate,
                binding,
                Some((selection.receiver, passing)),
            ),
            Applicable::Ambiguous(candidates) => self
                .method_ambiguous(source, &selection.member, &candidates, selection.trait_tier)
                .map(InvocationPlan::Complete),
        }
    }

    fn select_qualified_trait(
        &mut self,
        context: BodyContext<'_, '_>,
        request: DispatchRequest,
        owner: &CanonicalTarget,
        member: &Name,
        candidates: DispatchCandidates<CallableSignature>,
        typed_arguments: BTreeMap<ExprId, TypedExpression>,
    ) -> Result<InvocationPlan, BodyFlow> {
        let source = context.source;
        let name = NameKey::from_hir(member).expect("valid method name has canonical spelling");
        let explicit =
            match self.resolve_explicit_method_arguments(source, &request.call.type_arguments)? {
                Outcome::Known(arguments) => arguments,
                outcome => return Ok(InvocationPlan::Complete(outcome.map(|_| unreachable!()))),
            };

        if !explicit.is_empty()
            && !candidates
                .all
                .iter()
                .any(|candidate| candidate.generic_parameters().len() == explicit.len())
        {
            return self
                .type_argument_inference_failure(source, request.origin)
                .map(InvocationPlan::Complete);
        }

        let mut applicable = Applicable::None;
        let mut missing_subject = None;
        let mut found_candidates = false;
        for (callable, bindings) in
            candidates
                .first
                .resume(candidates.all.into_iter(), &request.call.arguments, |c| c)
        {
            let receiver = bindings
                .indices()
                .next()
                .ok_or(BodyTypingError::MissingMethodReceiver(callable.id()))?;
            let receiver_ty = typed_arguments[&request.call.arguments[receiver].value].ty;
            let Some(subject) = self.qualified_receiver_subject(owner, &callable, receiver_ty)?
            else {
                continue;
            };
            missing_subject = Some(subject);
            let candidates = match self.trait_method_candidates_for_owner(
                source,
                member.origin(),
                subject,
                &name,
                owner,
            )? {
                Outcome::Known(candidates) => candidates,
                outcome => return Ok(InvocationPlan::Complete(outcome.map(|_| unreachable!()))),
            };
            found_candidates |= !candidates.is_empty();
            for candidate in candidates
                .into_iter()
                .filter(|candidate| candidate.callable.id() == callable.id())
            {
                if !explicit.is_empty() && explicit.len() != candidate.explicit_parameters.len() {
                    continue;
                }
                let actual = bindings
                    .indices()
                    .map(|index| typed_arguments[&request.call.arguments[index].value].ty)
                    .collect::<Vec<_>>();
                let mut replacements = candidate.preset_replacements.clone();
                replacements.extend(
                    candidate
                        .explicit_parameters
                        .iter()
                        .cloned()
                        .zip(explicit.iter().copied()),
                );
                if exact_parameter_match(
                    self.signatures.types_mut(),
                    &candidate.callable,
                    &actual,
                    &mut replacements,
                )? {
                    applicable = applicable.include(candidate, || bindings.clone());
                }
            }
        }

        match applicable {
            Applicable::None if !found_candidates && missing_subject.is_some() => self
                .qualified_trait_impl_missing(
                    source,
                    member.origin(),
                    owner,
                    missing_subject.expect("receiver determines Self"),
                )
                .map(InvocationPlan::Complete),
            Applicable::None => self
                .method_not_found(source, member)
                .map(InvocationPlan::Complete),
            Applicable::One(candidate, binding) => {
                self.prepare_selected_method(context, request, member, candidate, binding, None)
            }
            Applicable::Ambiguous(candidates) => self
                .method_ambiguous(source, member, &candidates, true)
                .map(InvocationPlan::Complete),
        }
    }

    fn select_qualified_concrete(
        &mut self,
        context: BodyContext<'_, '_>,
        request: DispatchRequest,
        qualified_owner: &QualifiedMethodOwner,
        member: &Name,
        candidates: DispatchCandidates<InherentMethodTemplate>,
        typed_arguments: BTreeMap<ExprId, TypedExpression>,
    ) -> Result<InvocationPlan, BodyFlow> {
        let source = context.source;
        let presented = candidates
            .all
            .iter()
            .map(|candidate| candidate.callable().clone())
            .collect::<Vec<_>>();
        let explicit =
            match self.resolve_explicit_method_arguments(source, &request.call.type_arguments)? {
                Outcome::Known(arguments) => arguments,
                outcome => return Ok(InvocationPlan::Complete(outcome.map(|_| unreachable!()))),
            };

        if !explicit.is_empty()
            && !candidates
                .all
                .iter()
                .any(|candidate| candidate.explicit_parameters().len() == explicit.len())
        {
            return self
                .type_argument_inference_failure(source, request.origin)
                .map(InvocationPlan::Complete);
        }

        let mut applicable = Applicable::None;
        for (template, bindings) in candidates.first.resume(
            candidates.all.into_iter(),
            &request.call.arguments,
            InherentMethodTemplate::callable,
        ) {
            let subject = if template.has_receiver() {
                let Some(receiver_index) = bindings.indices().next() else {
                    continue;
                };
                let subject = self.method_subject(
                    typed_arguments[&request.call.arguments[receiver_index].value].ty,
                )?;
                if !qualified_owner.matches_subject(self.signatures.types(), subject)? {
                    continue;
                }
                Some(subject)
            } else {
                qualified_owner.fixed_subject
            };
            let candidate = match self.inherent_template_candidate(template, subject)? {
                Outcome::Known(Some(candidate)) => candidate,
                Outcome::Known(None) => continue,
                outcome => return Ok(InvocationPlan::Complete(outcome.map(|_| unreachable!()))),
            };
            if !explicit.is_empty() && explicit.len() != candidate.explicit_parameters.len() {
                continue;
            }
            let actual = bindings
                .indices()
                .map(|index| typed_arguments[&request.call.arguments[index].value].ty)
                .collect::<Vec<_>>();
            let mut replacements = candidate.preset_replacements.clone();
            replacements.extend(
                candidate
                    .explicit_parameters
                    .iter()
                    .cloned()
                    .zip(explicit.iter().copied()),
            );
            if exact_parameter_match(
                self.signatures.types_mut(),
                &candidate.callable,
                &actual,
                &mut replacements,
            )? {
                if let Some(constraint) = &candidate.owner_constraint
                    && candidate
                        .callable
                        .generic_parameters()
                        .iter()
                        .all(|parameter| replacements.contains_key(parameter))
                    && !constraint.matches(self.signatures.types_mut(), &replacements)?
                {
                    continue;
                }
                applicable = applicable.include(candidate, || bindings);
            }
        }

        match applicable {
            Applicable::None => self
                .overload_no_match(
                    source,
                    request.origin,
                    &request.call,
                    &presented,
                    &typed_arguments,
                )
                .map(InvocationPlan::Complete),
            Applicable::One(candidate, binding) => {
                self.prepare_selected_method(context, request, member, candidate, binding, None)
            }
            Applicable::Ambiguous(candidates) => self
                .method_ambiguous(source, member, &candidates, false)
                .map(InvocationPlan::Complete),
        }
    }

    fn prepare_selected_method(
        &mut self,
        context: BodyContext<'_, '_>,
        request: DispatchRequest,
        member: &Name,
        candidate: MethodCandidate,
        binding: ArgumentBinding,
        receiver: Option<(ExprId, ArgumentPassing)>,
    ) -> Result<InvocationPlan, BodyFlow> {
        let source = context.source;
        let receiver = if let Some((value, passing)) = receiver {
            let parameter = candidate.callable.parameters().first().ok_or(
                BodyTypingError::MissingMethodReceiver(candidate.callable.id()),
            )?;
            Some(ApplicationSlot {
                name: parameter.name().unwrap_or("self").into(),
                template: parameter.ty(),
                value,
                origin: self.expression_origin(source, value)?,
                related: self.parameter_span(&candidate.callable, parameter)?,
                evaluation_order: 0,
                custody: ExpectationCustody::Caller,
                passing,
            })
        } else {
            None
        };
        let slots = self.call_slots(
            request.ty.original,
            &candidate.callable,
            &request.call,
            binding,
            receiver,
        )?;
        let plan = self.prepare_application(
            source,
            ApplicationRequest {
                origin: request.origin,
                custody: ExpectationCustody::selection(request.ty.original),
                selection_work: request.ty.selection.as_ref(),
                generic_parameters: candidate.callable.generic_parameters(),
                slots: &slots,
                result_template: candidate.callable.result(),
                explicit_arguments: &request.call.type_arguments,
                explicit_parameters: Some(&candidate.explicit_parameters),
                preset_replacements: Some(&candidate.preset_replacements),
                allowed_ownership_parameter: None,
                ty: request.ty.expected,
                defer_underconstrained: false,
            },
        )?;
        Ok(InvocationPlan::Application {
            plan,
            continuation: Box::new(InvocationFrame::method(
                request.expression,
                request.origin,
                slots,
                request.call.callee,
                candidate,
                member.origin(),
                request.ty.selection,
            )),
        })
    }

    fn select_overload(
        &mut self,
        context: BodyContext<'_, '_>,
        request: DispatchRequest,
        candidates: DispatchCandidates<CallableSignature>,
        typed_arguments: BTreeMap<ExprId, TypedExpression>,
    ) -> Result<InvocationPlan, BodyFlow> {
        let source = context.source;
        let call = &request.call;
        let explicit_arguments = call
            .type_arguments
            .iter()
            .map(|&argument| self.type_occurrence(source, argument))
            .collect::<Result<Vec<_>, _>>()?;
        let mut explicit = Vec::with_capacity(explicit_arguments.len());
        let mut poison = PendingPoison::default();
        let mut unperformed = false;
        for argument in explicit_arguments {
            match argument {
                Outcome::Known(argument) => explicit.push(argument),
                Outcome::Poisoned(found) => poison.include(&found)?,
                Outcome::Deferred => return Ok(InvocationPlan::Complete(Outcome::Deferred)),
                Outcome::Unperformed | Outcome::NotApplicable => unperformed = true,
            }
        }
        if let Some(poison) = poison.take() {
            return Ok(InvocationPlan::Complete(Outcome::Poisoned(poison)));
        }
        if unperformed {
            return Ok(InvocationPlan::Complete(Outcome::Unperformed));
        }

        let mut applicable = Applicable::None;
        let mut had_explicit_arity_candidate = explicit.is_empty();
        for (callable, bindings) in
            candidates
                .first
                .resume(candidates.all.iter(), &call.arguments, |c| c)
        {
            if !explicit.is_empty() && explicit.len() != callable.generic_parameters().len() {
                continue;
            }
            had_explicit_arity_candidate = true;
            let actual = bindings
                .indices()
                .map(|argument| typed_arguments[&call.arguments[argument].value].ty)
                .collect::<Vec<_>>();
            let mut replacements = if explicit.is_empty() {
                BTreeMap::new()
            } else {
                callable
                    .generic_parameters()
                    .iter()
                    .cloned()
                    .zip(explicit.iter().copied())
                    .collect()
            };
            if exact_parameter_match(
                self.signatures.types_mut(),
                callable,
                &actual,
                &mut replacements,
            )? {
                applicable = applicable.include(callable.clone(), || bindings);
            }
        }

        match applicable {
            Applicable::None if !had_explicit_arity_candidate => self
                .type_argument_inference_failure(source, request.origin)
                .map(InvocationPlan::Complete),
            Applicable::None => self
                .overload_no_match(
                    source,
                    request.origin,
                    call,
                    &candidates.all,
                    &typed_arguments,
                )
                .map(InvocationPlan::Complete),
            Applicable::One(callable, binding) => self.prepare_callable_call(
                context,
                request.expression,
                request.origin,
                call,
                request.ty,
                (callable, Some(binding)),
            ),
            Applicable::Ambiguous(candidates) => self
                .overload_ambiguous(source, request.origin, &candidates)
                .map(InvocationPlan::Complete),
        }
    }
}
