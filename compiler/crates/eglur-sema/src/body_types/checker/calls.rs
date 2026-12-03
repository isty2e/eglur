use super::application::ApplicationPlan;
use super::invocation::InvocationFrame;
use super::*;

#[cfg(test)]
mod inference_tests;

impl QualifiedMethodOwner {
    pub(super) fn matches_subject(
        &self,
        types: &crate::CanonicalTypeStore,
        subject: TypeId,
    ) -> Result<bool, crate::TypeStoreError> {
        if self.fixed_subject.is_some_and(|fixed| fixed != subject) {
            return Ok(false);
        }
        Ok(match (types.kind(subject)?, &self.target) {
            (TypeKind::Primitive(found), CanonicalTarget::Primitive(owner)) => found == owner,
            (
                TypeKind::Nominal {
                    head: NominalHead::Intrinsic(found),
                    ..
                },
                CanonicalTarget::Intrinsic(owner),
            ) => found == owner,
            (
                TypeKind::Nominal {
                    head: NominalHead::Declaration(found),
                    ..
                },
                owner,
            ) => found == owner,
            _ => false,
        })
    }
}

impl<'input, 'hir, 'support> BodyChecker<'input, 'hir, 'support> {
    pub(super) fn qualified_method_owner(
        &mut self,
        source: &SemanticSource<'_>,
        origin: OriginId,
        written: &CanonicalTarget,
    ) -> Result<Outcome<QualifiedMethodOwner>, BodyFlow> {
        if let CanonicalTarget::Primitive(owner) = written {
            return Ok(Outcome::Known(QualifiedMethodOwner {
                target: written.clone(),
                fixed_subject: Some(self.signatures.types_mut().primitive(*owner)?),
            }));
        }
        if matches!(written, CanonicalTarget::Intrinsic(_)) {
            return Ok(Outcome::Known(QualifiedMethodOwner {
                target: written.clone(),
                fixed_subject: None,
            }));
        }
        match self.signatures.declaration(written) {
            FactState::Known(DeclarationSignature::TypeAlias {
                generic_parameters,
                value,
            }) => {
                if !generic_parameters.is_empty() {
                    let data = BTreeMap::from([
                        (
                            Box::<str>::from("expected_count"),
                            self.diagnostic_count(generic_parameters.len())?,
                        ),
                        (Box::<str>::from("actual_count"), self.diagnostic_count(0)?),
                    ]);
                    return self
                        .type_error(
                            source,
                            origin,
                            "TYPE_ARG_ARITY_MISMATCH",
                            "type argument arity mismatch: generic alias requires arguments",
                            data,
                        )
                        .map(Outcome::Poisoned);
                }
                let value = *value;
                if let TypeKind::Primitive(primitive) = self.signatures.types().kind(value)? {
                    return self.qualified_method_owner(
                        source,
                        origin,
                        &CanonicalTarget::Primitive(*primitive),
                    );
                }
                let target = match self.signatures.types().kind(value)? {
                    TypeKind::Nominal {
                        head: NominalHead::Declaration(target),
                        ..
                    } => target.clone(),
                    TypeKind::Nominal {
                        head: NominalHead::Intrinsic(intrinsic),
                        ..
                    } => CanonicalTarget::Intrinsic(*intrinsic),
                    _ => {
                        return Ok(Outcome::Known(QualifiedMethodOwner {
                            target: written.clone(),
                            fixed_subject: None,
                        }));
                    }
                };
                Ok(Outcome::Known(QualifiedMethodOwner {
                    target,
                    fixed_subject: Some(value),
                }))
            }
            FactState::Known(_) | FactState::NotApplicable => {
                Ok(Outcome::Known(QualifiedMethodOwner {
                    target: written.clone(),
                    fixed_subject: None,
                }))
            }
            FactState::Poisoned(poison) => Ok(Outcome::Poisoned(poison.clone())),
            FactState::Unperformed => Ok(Outcome::Unperformed),
        }
    }

    pub(super) fn method_subject(&self, receiver: TypeId) -> Result<TypeId, BodyFlow> {
        Ok(match self.signatures.types().kind(receiver)? {
            TypeKind::Reference { referent, .. } => *referent,
            _ => receiver,
        })
    }

    pub(super) fn qualified_receiver_subject(
        &self,
        owner: &CanonicalTarget,
        callable: &CallableSignature,
        actual: TypeId,
    ) -> Result<Option<TypeId>, BodyFlow> {
        let Some(receiver) = callable.parameters().first() else {
            return Ok(None);
        };
        Ok(match self.signatures.types().kind(receiver.ty())? {
            TypeKind::SelfType(found) if found == owner => Some(actual),
            TypeKind::Reference { referent, .. } if matches!(self.signatures.types().kind(*referent)?, TypeKind::SelfType(found) if found == owner) => {
                match self.signatures.types().kind(actual)? {
                    TypeKind::Reference { referent, .. } => Some(*referent),
                    _ => None,
                }
            }
            _ => None,
        })
    }

    pub(super) fn inherent_family_is_inaccessible(
        &self,
        module: ModuleId,
        methods: &[DefId],
    ) -> Result<bool, BodyFlow> {
        let Some(first) = methods.first() else {
            return Ok(false);
        };
        let method = self
            .collection
            .declaration(*first)
            .ok_or(BodyTypingError::UnknownDeclaration(*first))?;
        let owner = method
            .parent()
            .ok_or(BodyTypingError::MissingDeclarationParent(*first))?;
        if owner.module() == module {
            return Ok(false);
        }
        let owner = self
            .collection
            .declaration(owner)
            .ok_or(BodyTypingError::UnknownDeclaration(owner))?;
        Ok(!owner.visibility().is_public()
            || methods.iter().any(|method| {
                self.collection
                    .declaration(*method)
                    .is_some_and(|method| !method.visibility().is_public())
            }))
    }

    pub(super) fn inherent_method_candidates(
        &mut self,
        subject: TypeId,
        targets: &[DefId],
    ) -> Result<Outcome<Vec<MethodCandidate>>, BodyFlow> {
        let TypeKind::Nominal {
            head: NominalHead::Declaration(owner),
            substitution,
        } = self.signatures.types().kind(subject)?.clone()
        else {
            return Ok(Outcome::Known(Vec::new()));
        };
        let generic_parameters = match self.signatures.declaration(&owner) {
            FactState::Known(DeclarationSignature::Struct {
                generic_parameters, ..
            }) => generic_parameters.to_vec(),
            FactState::Poisoned(poison) => return Ok(Outcome::Poisoned(poison.clone())),
            FactState::Unperformed => return Ok(Outcome::Unperformed),
            FactState::Known(_) | FactState::NotApplicable => {
                return Ok(Outcome::Known(Vec::new()));
            }
        };
        let arguments = self.signatures.types().substitution(substitution)?.to_vec();
        let replacements = generic_parameters
            .into_iter()
            .zip(arguments)
            .collect::<BTreeMap<_, _>>();
        let mut candidates = Vec::new();
        for &target in targets {
            let target = CanonicalTarget::Source(target);
            let callable = match self.signatures.declaration(&target) {
                FactState::Known(DeclarationSignature::Callable(callable)) => self
                    .signatures
                    .callable(*callable)
                    .cloned()
                    .ok_or(BodyTypingError::UnknownCallable(*callable))?,
                FactState::Poisoned(poison) => return Ok(Outcome::Poisoned(poison.clone())),
                FactState::Unperformed => return Ok(Outcome::Unperformed),
                FactState::Known(_) | FactState::NotApplicable => continue,
            };
            let explicit_parameters = callable.generic_parameters().to_vec().into_boxed_slice();
            let callable = self.specialize_method_callable(
                &callable,
                &owner,
                subject,
                &replacements,
                explicit_parameters.iter().cloned(),
            )?;
            candidates.push(MethodCandidate {
                callable,
                explicit_parameters,
                preset_replacements: BTreeMap::new(),
                owner_constraint: None,
                dispatch: MethodDispatchTemplate::Direct,
            });
        }
        Ok(Outcome::Known(candidates))
    }

    pub(super) fn trait_method_candidates(
        &mut self,
        module: ModuleId,
        source: &SemanticSource<'_>,
        origin: OriginId,
        subject: TypeId,
        name: &NameKey,
    ) -> Result<Outcome<Vec<MethodCandidate>>, BodyFlow> {
        let mut candidates = Vec::new();
        for trait_target in self.visible_traits(module)? {
            match self.trait_method_candidates_for_owner(
                source,
                origin,
                subject,
                name,
                &trait_target,
            )? {
                Outcome::Known(found) => candidates.extend(found),
                Outcome::Poisoned(poison) => return Ok(Outcome::Poisoned(poison)),
                Outcome::Unperformed => return Ok(Outcome::Unperformed),
                Outcome::Deferred => return Ok(Outcome::Deferred),
                Outcome::NotApplicable => return Ok(Outcome::NotApplicable),
            }
        }
        Ok(Outcome::Known(candidates))
    }

    pub(super) fn trait_method_candidates_for_owner(
        &mut self,
        source: &SemanticSource<'_>,
        origin: OriginId,
        subject: TypeId,
        name: &NameKey,
        trait_target: &CanonicalTarget,
    ) -> Result<Outcome<Vec<MethodCandidate>>, BodyFlow> {
        let owner = self
            .current_owner
            .ok_or(BodyTypingError::MissingDiagnosticOwner)?;
        let trait_parameters = match self.signatures.declaration(trait_target) {
            FactState::Known(DeclarationSignature::Trait {
                generic_parameters, ..
            }) => generic_parameters.to_vec(),
            FactState::Poisoned(poison) => return Ok(Outcome::Poisoned(poison.clone())),
            FactState::Unperformed => return Ok(Outcome::Unperformed),
            FactState::Known(_) | FactState::NotApplicable => {
                return Ok(Outcome::Known(Vec::new()));
            }
        };
        let methods = self
            .signatures
            .trait_methods(trait_target)
            .iter()
            .filter(|method| method.name() == name)
            .map(|method| method.declaration().clone())
            .collect::<Vec<_>>();
        if methods.is_empty() {
            return Ok(Outcome::Known(Vec::new()));
        }
        let receiver_candidates = match self.trait_environment.receiver_candidates_for_trait(
            owner,
            self.signatures,
            subject,
            trait_target,
        )? {
            Ok(candidates) => candidates,
            Err(failure) => return self.normalization_failure_at(source, origin, failure),
        };
        let mut candidates = Vec::new();
        for method in methods {
            let callable = match self.signatures.declaration(&method) {
                FactState::Known(DeclarationSignature::Callable(callable)) => self
                    .signatures
                    .callable(*callable)
                    .cloned()
                    .ok_or(BodyTypingError::UnknownCallable(*callable))?,
                FactState::Poisoned(poison) => return Ok(Outcome::Poisoned(poison.clone())),
                FactState::Unperformed => return Ok(Outcome::Unperformed),
                FactState::Known(_) | FactState::NotApplicable => continue,
            };
            for receiver_candidate in &receiver_candidates {
                candidates.push(self.trait_method_candidate(
                    subject,
                    trait_target,
                    &trait_parameters,
                    &callable,
                    receiver_candidate,
                )?);
            }
        }
        Ok(Outcome::Known(candidates))
    }

    pub(super) fn trait_method_candidate(
        &mut self,
        subject: TypeId,
        trait_target: &CanonicalTarget,
        trait_parameters: &[GenericParameterId],
        callable: &CallableSignature,
        receiver: &TraitReceiverCandidate,
    ) -> Result<MethodCandidate, BodyFlow> {
        let trait_arguments = self
            .signatures
            .types()
            .substitution(receiver.trait_ref().substitution())?
            .to_vec();
        if trait_parameters.len() != trait_arguments.len() {
            return Err(BodyFlow::Internal(
                BodyTypingError::TraitMethodGenericArityMismatch {
                    trait_declaration: trait_target.clone(),
                    parameters: trait_parameters.len(),
                    arguments: trait_arguments.len(),
                },
            ));
        }
        let replacements = trait_parameters
            .iter()
            .cloned()
            .zip(trait_arguments)
            .collect::<BTreeMap<_, _>>();
        let explicit_parameters = callable.generic_parameters().to_vec().into_boxed_slice();
        let mut combined = receiver.generic_parameters().to_vec();
        combined.extend(explicit_parameters.iter().cloned());
        let callable = self.specialize_method_callable(
            callable,
            trait_target,
            subject,
            &replacements,
            combined,
        )?;
        let method = callable.declaration().clone();
        let mut preset_replacements = receiver.replacements().clone();
        preset_replacements.extend(replacements);
        Ok(MethodCandidate {
            callable,
            explicit_parameters,
            preset_replacements,
            owner_constraint: None,
            dispatch: MethodDispatchTemplate::Trait {
                subject,
                trait_ref: receiver.trait_ref().clone(),
                method,
            },
        })
    }

    pub(super) fn specialize_method_callable(
        &mut self,
        callable: &CallableSignature,
        owner: &CanonicalTarget,
        subject: TypeId,
        replacements: &BTreeMap<GenericParameterId, TypeId>,
        generic_parameters: impl IntoIterator<Item = GenericParameterId>,
    ) -> Result<CallableSignature, BodyFlow> {
        let parameter_types = callable
            .parameters()
            .iter()
            .map(|parameter| {
                self.specialize_member_type(parameter.ty(), replacements, owner, subject)
            })
            .collect::<Result<Vec<_>, _>>()?;
        let result =
            self.specialize_member_type(callable.result(), replacements, owner, subject)?;
        callable
            .with_specialized_contract(generic_parameters, parameter_types, result)
            .ok_or(BodyFlow::Internal(
                BodyTypingError::MethodSpecializationArityMismatch(callable.id()),
            ))
    }

    pub(super) fn visible_traits(
        &self,
        module: ModuleId,
    ) -> Result<Vec<CanonicalTarget>, BodyFlow> {
        let module_declarations = self
            .collection
            .module(module)
            .ok_or(BodyTypingError::UnknownModule(module))?;
        let mut traits = module_declarations
            .declarations()
            .filter(|declaration| declaration.kind() == DeclarationKind::Trait)
            .map(|declaration| CanonicalTarget::Source(declaration.id()))
            .collect::<BTreeSet<_>>();
        if module_declarations.declaration_poison().is_none()
            && module_declarations.import_poison().is_none()
        {
            for prelude in self.signatures.prelude_traits() {
                let name = prelude.name();
                if module_declarations
                    .candidates(Namespace::Type, name)
                    .is_empty()
                    && self
                        .imports
                        .lookup(module, Namespace::Type, name)
                        .is_empty()
                {
                    traits.insert(prelude.declaration().clone());
                }
            }
        }
        for import in module_declarations.imports() {
            let FactState::Known(bindings) = self.imports.fact(import.id()) else {
                continue;
            };
            for binding in bindings
                .iter()
                .filter(|binding| binding.namespace() == Namespace::Type)
            {
                for target in binding.targets() {
                    if matches!(
                        self.signatures.declaration(target),
                        FactState::Known(DeclarationSignature::Trait { .. })
                    ) {
                        traits.insert(target.clone());
                    }
                }
            }
        }
        Ok(traits.into_iter().collect())
    }

    pub(super) fn resolve_explicit_method_arguments(
        &mut self,
        source: &SemanticSource<'_>,
        arguments: &[TypeRefId],
    ) -> Result<Outcome<Vec<TypeId>>, BodyFlow> {
        let mut resolved = Vec::with_capacity(arguments.len());
        let mut poison = PendingPoison::default();
        let mut unperformed = false;
        for &argument in arguments {
            match self.type_occurrence(source, argument)? {
                Outcome::Known(argument) => resolved.push(argument),
                Outcome::Poisoned(found) => poison.include(&found)?,
                Outcome::Unperformed | Outcome::NotApplicable => unperformed = true,
                Outcome::Deferred => return Ok(Outcome::Deferred),
            }
        }
        if let Some(poison) = poison.take() {
            Ok(Outcome::Poisoned(poison))
        } else if unperformed {
            Ok(Outcome::Unperformed)
        } else {
            Ok(Outcome::Known(resolved))
        }
    }

    pub(super) fn bind_method_argument_indices(
        callable: &CallableSignature,
        arguments: &[CallArgument],
    ) -> Result<Vec<usize>, CallBindingFailure> {
        let Some(parameters) = callable.parameters().get(1..) else {
            return Err(CallBindingFailure::Missing { slot: 0 });
        };
        let mut bindings = vec![None; parameters.len()];
        let mut positional = 0;
        let mut saw_named = false;
        for (argument_index, argument) in arguments.iter().enumerate() {
            let slot = if let Some(name) = &argument.name {
                saw_named = true;
                let name = name
                    .text()
                    .ok_or(CallBindingFailure::InvalidName { argument_index })?;
                parameters
                    .iter()
                    .position(|parameter| parameter.name() == Some(name))
                    .ok_or(CallBindingFailure::UnknownNamed { argument_index })?
            } else {
                if saw_named {
                    return Err(CallBindingFailure::PositionalAfterNamed { argument_index });
                }
                if positional >= parameters.len() {
                    return Err(CallBindingFailure::TooMany { argument_index });
                }
                let slot = positional;
                positional += 1;
                slot
            };
            if bindings[slot].replace(argument_index).is_some() {
                return Err(CallBindingFailure::Duplicate {
                    argument_index,
                    slot,
                });
            }
        }
        bindings
            .into_iter()
            .enumerate()
            .map(|(slot, binding)| binding.ok_or(CallBindingFailure::Missing { slot }))
            .collect()
    }

    pub(super) fn adjusted_method_receiver(
        &mut self,
        callable: &CallableSignature,
        receiver: &TypedExpression,
    ) -> Result<Option<(TypeId, ArgumentPassing)>, BodyFlow> {
        let Some(parameter) = callable.parameters().first() else {
            return Ok(None);
        };
        let TypeKind::Reference {
            mutability: expected,
            ..
        } = self.signatures.types().kind(parameter.ty())?
        else {
            return Ok(Some((receiver.ty, ArgumentPassing::Value)));
        };
        let expected = *expected;
        if let TypeKind::Reference {
            mutability: actual,
            referent,
        } = self.signatures.types().kind(receiver.ty)?
        {
            let actual = *actual;
            let referent = *referent;
            if actual == expected {
                return Ok(Some((receiver.ty, ArgumentPassing::Value)));
            }
            if expected == ReferenceMutability::Shared && actual == ReferenceMutability::Mutable {
                return Ok(Some((
                    self.signatures
                        .types_mut()
                        .reference(ReferenceMutability::Shared, referent)?,
                    ArgumentPassing::Value,
                )));
            }
            return Ok(None);
        }
        if expected == ReferenceMutability::Mutable
            && !receiver.place.as_ref().is_some_and(TypedPlace::is_writable)
        {
            return Ok(None);
        }
        let passing = if receiver.place.is_some() {
            ArgumentPassing::BorrowPlace(expected)
        } else {
            ArgumentPassing::BorrowTemporary(expected)
        };
        Ok(Some((
            self.signatures
                .types_mut()
                .reference(expected, receiver.ty)?,
            passing,
        )))
    }

    pub(super) fn specialize_trait_ref(
        &mut self,
        trait_ref: &TraitRef,
        replacements: &BTreeMap<GenericParameterId, TypeId>,
    ) -> Result<TraitRef, BodyFlow> {
        let arguments = self
            .signatures
            .types()
            .substitution(trait_ref.substitution())?
            .to_vec()
            .into_iter()
            .map(|argument| {
                self.signatures
                    .types_mut()
                    .substitute(argument, replacements)
            })
            .collect::<Result<Vec<_>, _>>()?;
        let substitution = self.signatures.types_mut().intern_substitution(arguments)?;
        Ok(TraitRef::new(trait_ref.declaration().clone(), substitution))
    }

    pub(super) fn method_not_found<T>(
        &mut self,
        source: &SemanticSource<'_>,
        member: &Name,
    ) -> Result<Outcome<T>, BodyFlow> {
        let name = member.text().unwrap_or("<invalid>");
        self.type_error(
            source,
            member.origin(),
            "METHOD_NOT_FOUND",
            format!("method `{name}` not found for receiver type"),
            BTreeMap::new(),
        )
        .map(Outcome::Poisoned)
    }

    pub(super) fn qualified_trait_impl_missing<T>(
        &mut self,
        source: &SemanticSource<'_>,
        origin: OriginId,
        trait_target: &CanonicalTarget,
        subject: TypeId,
    ) -> Result<Outcome<T>, BodyFlow> {
        let FactState::Known(DeclarationSignature::Trait {
            generic_parameters, ..
        }) = self.signatures.declaration(trait_target)
        else {
            return Ok(Outcome::Unperformed);
        };
        let parameters = generic_parameters.to_vec();
        let arguments = parameters
            .into_iter()
            .map(|parameter| self.signatures.types_mut().generic_parameter(parameter))
            .collect::<Result<Vec<_>, _>>()?;
        let substitution = self.signatures.types_mut().intern_substitution(arguments)?;
        let trait_ref = TraitRef::new(trait_target.clone(), substitution);
        let data = BTreeMap::from([
            (
                Box::<str>::from("trait"),
                DiagnosticDataValue::from(self.format_trait_ref(&trait_ref)?),
            ),
            (
                Box::<str>::from("type"),
                DiagnosticDataValue::from(self.format_type(subject)?),
            ),
        ]);
        self.type_error(
            source,
            origin,
            "TRAIT_BOUND_NOT_SATISFIED",
            "trait bound is not satisfied",
            data,
        )
        .map(Outcome::Poisoned)
    }

    pub(super) fn method_ambiguous(
        &mut self,
        source: &SemanticSource<'_>,
        member: &Name,
        candidates: &[MethodCandidate],
        trait_tier: bool,
    ) -> Result<Outcome<TypedExpression>, BodyFlow> {
        let rendered = candidates
            .iter()
            .map(|candidate| self.qualified_method_label(candidate.callable.declaration()))
            .collect::<Result<Vec<_>, _>>()?;
        let related = candidates
            .iter()
            .zip(&rendered)
            .filter_map(|(candidate, rendered)| {
                self.target_span(candidate.callable.declaration())
                    .map(|span| {
                        RelatedSpan::new(span, format!("candidate `{rendered}` declared here"))
                            .expect("rendered candidate label is non-empty")
                    })
            })
            .collect::<Vec<_>>();
        let code = if trait_tier {
            "TRAIT_METHOD_AMBIGUOUS"
        } else {
            "OVERLOAD_AMBIGUOUS"
        };
        let name = member.text().unwrap_or("<invalid>");
        let message = if trait_tier {
            format!(
                "trait method `{name}` is ambiguous among {}; use a fully qualified call",
                rendered.join(", ")
            )
        } else {
            format!("overload method `{name}` is ambiguous")
        };
        self.type_error_with_related(
            source,
            member.origin(),
            code,
            message,
            related,
            BTreeMap::from([
                (Box::<str>::from("name"), DiagnosticDataValue::from(name)),
                (
                    Box::<str>::from("candidates"),
                    DiagnosticDataValue::from(rendered.join("; ")),
                ),
            ]),
        )
        .map(Outcome::Poisoned)
    }

    pub(super) fn qualified_method_label(
        &self,
        target: &CanonicalTarget,
    ) -> Result<String, BodyFlow> {
        let CanonicalTarget::Source(method) = target else {
            return Ok(self.target_label(target));
        };
        let method_declaration = self
            .collection
            .declaration(*method)
            .ok_or(BodyTypingError::UnknownDeclaration(*method))?;
        let owner = method_declaration
            .parent()
            .ok_or(BodyTypingError::MissingDeclarationParent(*method))?;
        let owner = self
            .collection
            .declaration(owner)
            .ok_or(BodyTypingError::UnknownDeclaration(owner))?;
        Ok(format!(
            "{}.{}",
            owner
                .name()
                .map(NameKey::spelling)
                .unwrap_or_else(|| "<owner>".to_owned()),
            method_declaration
                .name()
                .map(NameKey::spelling)
                .unwrap_or_else(|| "<method>".to_owned())
        ))
    }

    pub(super) fn bind_call_argument_indices(
        callable: &CallableSignature,
        arguments: &[CallArgument],
    ) -> Result<Vec<usize>, CallBindingFailure> {
        let parameters = callable.parameters();
        let mut bindings = vec![None; parameters.len()];
        let mut positional = 0;
        let mut saw_named = false;
        for (argument_index, argument) in arguments.iter().enumerate() {
            let slot = if let Some(name) = &argument.name {
                saw_named = true;
                let name = name
                    .text()
                    .ok_or(CallBindingFailure::InvalidName { argument_index })?;
                parameters
                    .iter()
                    .position(|parameter| parameter.name() == Some(name))
                    .ok_or(CallBindingFailure::UnknownNamed { argument_index })?
            } else {
                if saw_named {
                    return Err(CallBindingFailure::PositionalAfterNamed { argument_index });
                }
                if positional >= parameters.len() {
                    return Err(CallBindingFailure::TooMany { argument_index });
                }
                let slot = positional;
                positional += 1;
                slot
            };
            if bindings[slot].replace(argument_index).is_some() {
                return Err(CallBindingFailure::Duplicate {
                    argument_index,
                    slot,
                });
            }
        }
        bindings
            .into_iter()
            .enumerate()
            .map(|(slot, binding)| binding.ok_or(CallBindingFailure::Missing { slot }))
            .collect()
    }

    pub(super) fn overload_no_match(
        &mut self,
        source: &SemanticSource<'_>,
        origin: OriginId,
        call: &CallExpr,
        candidates: &[CallableSignature],
        typed_arguments: &BTreeMap<ExprId, TypedExpression>,
    ) -> Result<Outcome<TypedExpression>, BodyFlow> {
        let actual = call
            .arguments
            .iter()
            .map(|argument| typed_arguments[&argument.value].ty)
            .collect::<Vec<_>>();
        let actual = self.signatures.types_mut().tuple(actual)?;
        let rendered = self.format_callable_candidates(candidates)?;
        let related = self.callable_candidate_spans(candidates, &rendered)?;
        let poison = self.type_error_with_related(
            source,
            origin,
            "CALL_ARG_TYPE_MISMATCH",
            "call argument type mismatch because no overload candidate matches",
            related,
            BTreeMap::from([
                (
                    Box::<str>::from("reason"),
                    DiagnosticDataValue::from("overload_no_match"),
                ),
                (
                    Box::<str>::from("actual_type"),
                    DiagnosticDataValue::from(self.format_type(actual)?),
                ),
                (
                    Box::<str>::from("candidates"),
                    DiagnosticDataValue::from(rendered.join("; ")),
                ),
            ]),
        )?;
        Ok(Outcome::Poisoned(poison))
    }

    pub(super) fn overload_ambiguous(
        &mut self,
        source: &SemanticSource<'_>,
        origin: OriginId,
        candidates: &[CallableSignature],
    ) -> Result<Outcome<TypedExpression>, BodyFlow> {
        let rendered = self.format_callable_candidates(candidates)?;
        let related = self.callable_candidate_spans(candidates, &rendered)?;
        let name = candidates
            .first()
            .map(|candidate| self.target_label(candidate.declaration()))
            .unwrap_or_else(|| "<overload>".to_owned());
        let poison = self.type_error_with_related(
            source,
            origin,
            "OVERLOAD_AMBIGUOUS",
            format!("overload `{name}` is ambiguous"),
            related,
            BTreeMap::from([
                (Box::<str>::from("name"), DiagnosticDataValue::from(name)),
                (
                    Box::<str>::from("candidates"),
                    DiagnosticDataValue::from(rendered.join("; ")),
                ),
            ]),
        )?;
        Ok(Outcome::Poisoned(poison))
    }

    pub(super) fn format_callable_candidates(
        &self,
        candidates: &[CallableSignature],
    ) -> Result<Vec<String>, BodyFlow> {
        candidates
            .iter()
            .map(|candidate| self.format_callable_signature(candidate))
            .collect()
    }

    pub(super) fn format_callable_signature(
        &self,
        callable: &CallableSignature,
    ) -> Result<String, BodyFlow> {
        let owner = self
            .current_owner
            .ok_or(BodyTypingError::MissingDiagnosticOwner)?;
        Ok(DiagnosticTypeRenderer::new(
            self.collection,
            self.signatures.diagnostic_type_names(),
            &*self.signatures,
            owner,
        )
        .render_callable_signature(callable)?)
    }

    pub(super) fn callable_candidate_spans(
        &self,
        candidates: &[CallableSignature],
        rendered: &[String],
    ) -> Result<Vec<RelatedSpan>, BodyFlow> {
        candidates
            .iter()
            .zip(rendered)
            .filter_map(|(candidate, rendered)| {
                let CanonicalTarget::Source(declaration) = candidate.declaration() else {
                    return None;
                };
                Some(self.source_item(*declaration).map(|(_, source, _, item)| {
                    RelatedSpan::new(
                        source
                            .origin_span(item.origin())
                            .cloned()
                            .expect("semantic source covers every HIR origin"),
                        format!("candidate `{rendered}` declared here"),
                    )
                    .expect("rendered candidate label is non-empty")
                }))
            })
            .collect::<Result<Vec<_>, BodyTypingError>>()
            .map_err(BodyFlow::from)
    }

    pub(super) fn type_intrinsic_unit_constructor(
        &mut self,
        context: BodyContext<'_, '_>,
        expression: ExprId,
        origin: OriginId,
        target: &CanonicalTarget,
        constructor: &crate::ConstructorSignature,
        request: TypeRequest,
    ) -> Result<Outcome<TypedExpression>, BodyFlow> {
        let BodyContext { source, body, .. } = context;
        let qualified = body
            .expression(expression)
            .and_then(|value| match value.kind() {
                ExprKind::Name(path) => Some(path.is_qualified()),
                _ => None,
            })
            .unwrap_or(false);
        let work = request.work.clone();
        let ApplicationPlan::Complete(outcome) = self.prepare_application(
            source,
            ApplicationRequest {
                origin,
                custody: request.custody(),
                selection_work: work.as_ref(),
                generic_parameters: constructor.generic_parameters(),
                slots: &[],
                result_template: constructor.result(),
                explicit_arguments: &[],
                explicit_parameters: None,
                preset_replacements: None,
                allowed_ownership_parameter: self
                    .conditional_ownership_parameter(target, constructor.generic_parameters()),
                ty: request,
                defer_underconstrained: !qualified && self.is_reserved_constructor(target),
            },
        )?
        else {
            unreachable!("unit constructors have no child expressions");
        };
        self.finish_invocation(
            context,
            InvocationFrame::construction(
                expression,
                origin,
                Vec::new(),
                target.clone(),
                constructor.generic_parameters().into(),
                work,
            ),
            outcome,
        )
    }

    pub(super) fn bind_call_slots(
        &mut self,
        source: &SemanticSource<'_>,
        call_origin: OriginId,
        original: Option<ExpressionKey>,
        callable: &CallableSignature,
        call: &CallExpr,
    ) -> Result<Outcome<Vec<ApplicationSlot>>, BodyFlow> {
        let arguments = &call.arguments;
        let parameters = callable.parameters();
        let bindings = match Self::bind_call_argument_indices(callable, arguments) {
            Ok(bindings) => bindings,
            Err(CallBindingFailure::InvalidName { argument_index }) => {
                let name = arguments[argument_index]
                    .name
                    .as_ref()
                    .ok_or(BodyTypingError::InconsistentOverloadBinding)?;
                let poison = source.invalid_poison(name.origin()).cloned().ok_or(
                    BodyTypingError::MissingOriginSpan {
                        file: source.file(),
                        origin: name.origin(),
                    },
                )?;
                return Ok(Outcome::Poisoned(poison));
            }
            Err(CallBindingFailure::UnknownNamed { argument_index }) => {
                let argument = &arguments[argument_index];
                let name = argument
                    .name
                    .as_ref()
                    .and_then(|name| name.text())
                    .ok_or(BodyTypingError::InconsistentOverloadBinding)?;
                let data =
                    BTreeMap::from([(Box::<str>::from("name"), DiagnosticDataValue::from(name))]);
                return self
                    .type_error(
                        source,
                        argument.origin,
                        "CALL_UNKNOWN_NAMED_ARG",
                        format!("call has unknown named argument `{name}`"),
                        data,
                    )
                    .map(Outcome::Poisoned);
            }
            Err(CallBindingFailure::PositionalAfterNamed { argument_index }) => {
                return self
                    .type_error(
                        source,
                        arguments[argument_index].origin,
                        "CALL_POSITIONAL_AFTER_NAMED",
                        "call positional argument violates named-argument order",
                        BTreeMap::new(),
                    )
                    .map(Outcome::Poisoned);
            }
            Err(CallBindingFailure::TooMany { argument_index }) => {
                return self
                    .type_error(
                        source,
                        arguments[argument_index].origin,
                        "CALL_TOO_MANY_ARGS",
                        "call has too many arguments for the selected callable",
                        BTreeMap::new(),
                    )
                    .map(Outcome::Poisoned);
            }
            Err(CallBindingFailure::Duplicate {
                argument_index,
                slot,
            }) => {
                let name = parameters[slot]
                    .name()
                    .map_or_else(|| format!("#{slot}"), str::to_owned);
                let data = BTreeMap::from([(
                    Box::<str>::from("name"),
                    DiagnosticDataValue::from(name.as_str()),
                )]);
                return self
                    .type_error(
                        source,
                        arguments[argument_index].origin,
                        "CALL_DUPLICATE_NAMED_ARG",
                        format!("call has duplicate named argument `{name}`"),
                        data,
                    )
                    .map(Outcome::Poisoned);
            }
            Err(CallBindingFailure::Missing { slot }) => {
                let parameter = parameters[slot]
                    .name()
                    .map_or_else(|| format!("#{slot}"), str::to_owned);
                let data = BTreeMap::from([(
                    Box::<str>::from("parameter"),
                    DiagnosticDataValue::from(parameter.as_str()),
                )]);
                return self
                    .type_error(
                        source,
                        call_origin,
                        "CALL_MISSING_ARG",
                        format!("call argument is missing required parameter `{parameter}`"),
                        data,
                    )
                    .map(Outcome::Poisoned);
            }
        };

        let mut slots = Vec::with_capacity(parameters.len());
        for (slot, parameter) in parameters.iter().enumerate() {
            let argument_index = bindings[slot];
            let argument = &arguments[argument_index];
            slots.push(ApplicationSlot {
                name: parameter
                    .name()
                    .map_or_else(|| format!("#{slot}").into_boxed_str(), Box::<str>::from),
                template: parameter.ty(),
                value: argument.value,
                origin: argument.origin,
                related: self.parameter_span(callable, parameter)?,
                evaluation_order: argument_index,
                custody: ExpectationCustody::call_argument(original, argument_index),
                passing: ArgumentPassing::Value,
            });
        }
        Ok(Outcome::Known(slots))
    }

    pub(super) fn parameter_span(
        &self,
        callable: &CallableSignature,
        parameter: &CallableParameter,
    ) -> Result<Option<SourceSpan>, BodyFlow> {
        let (CanonicalTarget::Source(declaration), Some(pattern)) =
            (callable.declaration(), parameter.source_pattern())
        else {
            return Ok(None);
        };
        let (_, source, hir, _) = self.source_item(*declaration)?;
        let Some(body) = callable.body() else {
            return Ok(None);
        };
        let pattern = hir
            .body(body)
            .pattern(pattern)
            .ok_or(BodyTypingError::WrongBodyPattern(pattern))?;
        Ok(source.origin_span(pattern.origin()).cloned())
    }

    pub(super) fn adjust_application_value(
        &mut self,
        slot: &ApplicationSlot,
        mut value: TypedExpression,
    ) -> Result<TypedExpression, BodyFlow> {
        if matches!(
            self.signatures.types().kind(value.ty)?,
            TypeKind::Reference { .. }
        ) {
            return Ok(value);
        }
        let mutability = match slot.passing {
            ArgumentPassing::Value => return Ok(value),
            ArgumentPassing::BorrowPlace(mutability)
            | ArgumentPassing::BorrowTemporary(mutability) => mutability,
        };
        value.ty = self
            .signatures
            .types_mut()
            .reference(mutability, value.ty)?;
        value.place = None;
        value.numeric_constant = None;
        Ok(value)
    }

    pub(super) fn discard_unreachable_enclosing_transfers(
        &mut self,
        candidates: &[ControlTransfer],
        enclosing_regions: &[ControlRegionKey],
    ) {
        let unreachable = candidates
            .iter()
            .filter(|transfer| enclosing_regions.contains(transfer.target()))
            .collect::<BTreeSet<_>>();
        self.transfers
            .retain(|transfer| !unreachable.contains(transfer));
    }

    pub(super) fn type_argument_inference_failure<T>(
        &mut self,
        source: &SemanticSource<'_>,
        origin: OriginId,
    ) -> Result<Outcome<T>, BodyFlow> {
        self.type_error(
            source,
            origin,
            "TYPE_ARG_INFERENCE_FAILED",
            "type argument inference failed to produce one complete substitution",
            BTreeMap::new(),
        )
        .map(Outcome::Poisoned)
    }

    pub(super) fn specialize_if_resolved(
        &mut self,
        template: TypeId,
        parameters: &BTreeSet<GenericParameterId>,
        replacements: &BTreeMap<GenericParameterId, TypeId>,
    ) -> Result<Option<TypeId>, BodyFlow> {
        if self.type_mentions_unresolved(template, parameters, replacements)? {
            return Ok(None);
        }
        Ok(Some(
            self.signatures
                .types_mut()
                .substitute(template, replacements)?,
        ))
    }

    pub(super) fn type_mentions_unresolved(
        &self,
        root: TypeId,
        parameters: &BTreeSet<GenericParameterId>,
        replacements: &BTreeMap<GenericParameterId, TypeId>,
    ) -> Result<bool, BodyFlow> {
        let mut pending = vec![root];
        let mut seen = BTreeSet::new();
        while let Some(current) = pending.pop() {
            if !seen.insert(current) {
                continue;
            }
            match self.signatures.types().kind(current)? {
                TypeKind::GenericParameter(parameter)
                    if parameters.contains(parameter) && !replacements.contains_key(parameter) =>
                {
                    return Ok(true);
                }
                TypeKind::Nominal { substitution, .. } => pending.extend(
                    self.signatures
                        .types()
                        .substitution(*substitution)?
                        .iter()
                        .copied(),
                ),
                TypeKind::Reference { referent, .. } | TypeKind::RawPointer { referent, .. } => {
                    pending.push(*referent)
                }
                TypeKind::Tuple(elements) | TypeKind::ErrorUnion(elements) => {
                    pending.extend(elements.iter().copied());
                }
                TypeKind::Callable { parameters, result } => {
                    pending.extend(parameters.iter().copied());
                    pending.push(*result);
                }
                TypeKind::AssociatedProjection(projection) => {
                    pending.push(projection.base());
                    pending.extend(
                        self.signatures
                            .types()
                            .substitution(projection.trait_ref().substitution())?
                            .iter()
                            .copied(),
                    );
                }
                TypeKind::Never
                | TypeKind::Primitive(_)
                | TypeKind::GenericParameter(_)
                | TypeKind::SelfType(_) => {}
            }
        }
        Ok(false)
    }

    pub(super) fn infer_constraints(
        &self,
        template: TypeId,
        actual: TypeId,
        parameters: &BTreeSet<GenericParameterId>,
        replacements: &mut BTreeMap<GenericParameterId, TypeId>,
    ) -> Result<ConstraintOutcome, BodyFlow> {
        #[cfg(test)]
        inference_tests::observe_visit();
        let template_kind = self.signatures.types().kind(template)?;
        if let TypeKind::GenericParameter(parameter) = template_kind {
            if !parameters.contains(parameter) {
                return Ok(ConstraintOutcome::NoEvidence);
            }
            if let Some(&existing) = replacements.get(parameter) {
                if actual == self.signatures.types().never() || existing == actual {
                    return Ok(ConstraintOutcome::Evidence);
                }
                return Ok(ConstraintOutcome::Conflict);
            }
            replacements.insert(parameter.clone(), actual);
            return Ok(ConstraintOutcome::Evidence);
        }
        let actual_kind = self.signatures.types().kind(actual)?;
        let pairs = match (template_kind, actual_kind) {
            (
                TypeKind::Nominal {
                    head: template_head,
                    substitution: template_substitution,
                },
                TypeKind::Nominal {
                    head: actual_head,
                    substitution: actual_substitution,
                },
            ) if template_head == actual_head => self
                .signatures
                .types()
                .substitution(*template_substitution)?
                .iter()
                .copied()
                .zip(
                    self.signatures
                        .types()
                        .substitution(*actual_substitution)?
                        .iter()
                        .copied(),
                )
                .collect::<Vec<_>>(),
            (TypeKind::Tuple(template), TypeKind::Tuple(actual))
                if template.len() == actual.len() =>
            {
                template
                    .iter()
                    .copied()
                    .zip(actual.iter().copied())
                    .collect()
            }
            (
                TypeKind::Callable {
                    parameters: template_parameters,
                    result: template_result,
                },
                TypeKind::Callable {
                    parameters: actual_parameters,
                    result: actual_result,
                },
            ) if template_parameters.len() == actual_parameters.len() => template_parameters
                .iter()
                .copied()
                .zip(actual_parameters.iter().copied())
                .chain([(*template_result, *actual_result)])
                .collect(),
            (
                TypeKind::Reference {
                    mutability: template_mutability,
                    referent: template_referent,
                },
                TypeKind::Reference {
                    mutability: actual_mutability,
                    referent: actual_referent,
                },
            ) if template_mutability == actual_mutability
                || (*template_mutability == ReferenceMutability::Shared
                    && *actual_mutability == ReferenceMutability::Mutable) =>
            {
                vec![(*template_referent, *actual_referent)]
            }
            (
                TypeKind::RawPointer {
                    mutability: template_mutability,
                    referent: template_referent,
                },
                TypeKind::RawPointer {
                    mutability: actual_mutability,
                    referent: actual_referent,
                },
            ) if template_mutability == actual_mutability
                || (*template_mutability == RawPointerMutability::Const
                    && *actual_mutability == RawPointerMutability::Mutable) =>
            {
                vec![(*template_referent, *actual_referent)]
            }
            _ => return Ok(ConstraintOutcome::NoEvidence),
        };
        #[cfg(test)]
        inference_tests::observe_pairs(pairs.len());
        let mut outcome = ConstraintOutcome::NoEvidence;
        for (template, actual) in pairs {
            match self.infer_constraints(template, actual, parameters, replacements)? {
                ConstraintOutcome::Conflict => return Ok(ConstraintOutcome::Conflict),
                ConstraintOutcome::Evidence => outcome = ConstraintOutcome::Evidence,
                ConstraintOutcome::NoEvidence => {}
            }
        }
        Ok(outcome)
    }

    pub(super) fn validate_type_arguments(
        &mut self,
        source: &SemanticSource<'_>,
        origin: OriginId,
        parameters: &[GenericParameterId],
        replacements: &BTreeMap<GenericParameterId, TypeId>,
        allowed_ownership_parameter: Option<&GenericParameterId>,
    ) -> Result<Option<Poison>, BodyFlow> {
        for parameter in parameters {
            let replacement = replacements[parameter];
            let admitted_conditional_payload = if allowed_ownership_parameter == Some(parameter) {
                match self.signatures.types().ownership_root(replacement)? {
                    Some(crate::OwnershipRoot::Direct { payload }) => {
                        !self.signatures.types().contains_ownership(payload)?
                    }
                    Some(crate::OwnershipRoot::Optional { .. })
                    | Some(crate::OwnershipRoot::Result { .. })
                    | None => false,
                }
            } else {
                false
            };
            if self.signatures.types().contains_ownership(replacement)?
                && !admitted_conditional_payload
            {
                return self
                    .type_error(
                        source,
                        origin,
                        "OWNERSHIP_TYPE_POSITION_FORBIDDEN",
                        "Own type position is forbidden for a generic argument",
                        BTreeMap::new(),
                    )
                    .map(Some);
            }
        }
        for parameter in parameters {
            if self
                .signatures
                .types()
                .contains_reference(replacements[parameter])?
            {
                return self
                    .type_error(
                        source,
                        origin,
                        "REFERENCE_TYPE_POSITION_FORBIDDEN",
                        "reference type position is forbidden for a generic argument",
                        BTreeMap::new(),
                    )
                    .map(Some);
            }
        }
        Ok(None)
    }

    pub(super) fn conditional_ownership_parameter<'a>(
        &self,
        target: &CanonicalTarget,
        parameters: &'a [GenericParameterId],
    ) -> Option<&'a GenericParameterId> {
        self.is_reserved_constructor(target)
            .then(|| parameters.first())
            .flatten()
    }

    pub(super) fn call_argument_mismatch(
        &mut self,
        source: &SemanticSource<'_>,
        slot: &ApplicationSlot,
        expected: TypeId,
        actual: TypeId,
    ) -> Result<Poison, BodyFlow> {
        let data = BTreeMap::from([
            (
                Box::<str>::from("reason"),
                DiagnosticDataValue::from("parameter_type"),
            ),
            (
                Box::<str>::from("parameter"),
                DiagnosticDataValue::from(slot.name.as_ref()),
            ),
            (
                Box::<str>::from("expected_type"),
                DiagnosticDataValue::from(self.format_type(expected)?),
            ),
            (
                Box::<str>::from("actual_type"),
                DiagnosticDataValue::from(self.format_type(actual)?),
            ),
        ]);
        let related = slot.related.clone().map(|span| {
            RelatedSpan::new(span, "parameter declared here")
                .expect("static related-span label is non-empty")
        });
        self.type_error_with_related(
            source,
            slot.origin,
            "CALL_ARG_TYPE_MISMATCH",
            format!("call argument type mismatch for parameter `{}`", slot.name),
            related,
            data,
        )
    }

    pub(super) fn check_callable_requirements(
        &mut self,
        source: &SemanticSource<'_>,
        origin: OriginId,
        requirements: &[CallableRequirement],
        replacements: &BTreeMap<GenericParameterId, TypeId>,
    ) -> Result<Option<Poison>, BodyFlow> {
        for requirement in requirements {
            match requirement {
                CallableRequirement::FixedWidthInteger(template) => {
                    let actual = self
                        .signatures
                        .types_mut()
                        .substitute(*template, replacements)?;
                    if !self.is_fixed_width_integer(actual)? {
                        let data = BTreeMap::from([
                            (
                                Box::<str>::from("reason"),
                                DiagnosticDataValue::from("type_family"),
                            ),
                            (
                                Box::<str>::from("expected_family"),
                                DiagnosticDataValue::from("FixedWidthInteger"),
                            ),
                            (
                                Box::<str>::from("actual_type"),
                                DiagnosticDataValue::from(self.format_type(actual)?),
                            ),
                        ]);
                        return self
                            .type_error(
                                source,
                                origin,
                                "CALL_ARG_TYPE_MISMATCH",
                                "call argument type mismatch with the required type family",
                                data,
                            )
                            .map(Some);
                    }
                }
            }
        }
        Ok(None)
    }

    pub(super) fn record_trait_obligations(
        &mut self,
        site: ExpressionKey,
        source: &SemanticSource<'_>,
        origin: OriginId,
        parameters: &[GenericParameterId],
        replacements: &BTreeMap<GenericParameterId, TypeId>,
        preparation: Option<&crate::AnalysisRootTicket>,
    ) -> Result<(), BodyFlow> {
        if parameters.is_empty() {
            return Ok(());
        }
        if self.analysis_work.is_some() && preparation.is_none() {
            return Err(BodyTypingError::MissingProofPreparation(site).into());
        }
        self.expectation_work(source.file(), ExpectationCustody::Caller, preparation)?;
        let owner = self
            .current_owner
            .ok_or(BodyTypingError::MissingDiagnosticOwner)?;
        for parameter in parameters {
            let (record, types) = self
                .signatures
                .generic_parameter_record_with_types(parameter);
            let record = match record {
                FactState::Known(record) => record,
                FactState::Unperformed | FactState::Poisoned(_) | FactState::NotApplicable => {
                    return Err(BodyFlow::Internal(
                        BodyTypingError::UnavailableGenericParameter(parameter.clone()),
                    ));
                }
            };
            for bound_index in 0..record.signature().declared_bounds().len() {
                let ticket = match &mut self.analysis_work {
                    Some(work) => Some(work.bound_ticket(site, record, bound_index)?),
                    None => None,
                };
                #[cfg(test)]
                work::tests::proof_attachment::before_bound_preparation(
                    site,
                    record.id(),
                    bound_index,
                );
                let declared = record.signature().declared_bounds()[bound_index].clone();
                let bound = crate::signatures::InstantiatedParameterBound::instantiate(
                    declared,
                    replacements[parameter],
                    types,
                    replacements,
                )?;
                let destination = match parameter {
                    GenericParameterId::Source(declaration) => {
                        let owner = self
                            .collection
                            .declaration(*declaration)
                            .and_then(|declaration| declaration.parent())
                            .ok_or(BodyTypingError::MissingDeclarationParent(*declaration))?;
                        let subject = types.generic_parameter(parameter.clone())?;
                        Some(
                            self.trait_environment
                                .declared_witness_for_obligation(
                                    owner,
                                    &TraitObligation::new(subject, bound.declared().clone()),
                                )
                                .ok_or_else(|| {
                                    BodyTypingError::MissingBoundWitness(parameter.clone())
                                })?,
                        )
                    }
                    GenericParameterId::Trusted { .. } => None,
                };
                let obligation = bound.into_obligation();
                if let Some(ticket) = ticket {
                    let work = self
                        .analysis_work
                        .as_mut()
                        .expect("ticket requires explicit work");
                    let BodyProofInputs::Metered(inputs) = &mut self.proof_inputs else {
                        return Err(BodyTypingError::ProofInputModeMismatch.into());
                    };
                    inputs.push_bound(work.accounting, site, record.id(), bound_index, ticket)?;
                }
                self.obligations.push(PendingTraitObligation {
                    site,
                    owner,
                    location: SemanticLocation::origin(source.file(), origin),
                    parameter: parameter.clone(),
                    bound_index,
                    subject: obligation.subject(),
                    trait_ref: obligation.trait_ref().clone(),
                    destination,
                });
            }
        }
        Ok(())
    }

    pub(super) fn intern_callable_instance(
        &mut self,
        signature: CallableSignatureId,
        substitution: SubstId,
    ) -> Result<CallableInstanceId, BodyFlow> {
        if let Some(&id) = self.callable_instance_ids.get(&(signature, substitution)) {
            return Ok(id);
        }
        let id = CallableInstanceId::from_index(self.callable_instances.len())?;
        self.callable_instances.push(CallableInstance {
            id,
            signature,
            substitution,
        });
        self.callable_instance_ids
            .insert((signature, substitution), id);
        Ok(id)
    }
}
