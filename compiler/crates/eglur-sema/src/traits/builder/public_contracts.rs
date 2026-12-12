use std::collections::{BTreeSet, VecDeque};

use eglur_hir::ItemKind;

use super::*;
use crate::ResolvedType;
use crate::diagnostic::record_public_contract_visibility_violation;
use crate::signatures::TypeOccurrenceId;
use crate::signatures::public_contracts::{
    conformance_is_externally_reachable, first_unnameable_trait, first_unnameable_type,
};

enum ContractCheck {
    Nameable,
    Unnameable,
    Poisoned(Poison),
    Unperformed,
}

pub(super) fn validate_public_impl_bindings(
    collection: &DeclarationCollection,
    sources: &[SemanticSource<'_>],
    signatures: &mut DeclarationSignatures,
    diagnostics: &mut DiagnosticStore,
    environment: &mut TraitEnvironment,
) -> Result<bool, TraitEnvironmentError> {
    let source_map = sources
        .iter()
        .map(|source| (source.file(), source))
        .collect::<BTreeMap<_, _>>();
    let dependencies = signatures.application_dependencies(collection);

    for input in environment.implementation_validation_inputs() {
        let CanonicalTarget::Source(owner) = input.implementation else {
            continue;
        };
        if input.existing_poison.is_some()
            || !conformance_is_externally_reachable(collection, signatures.types(), &input.header)?
        {
            continue;
        }
        let target = CanonicalTarget::Source(owner);
        let bindings = match signatures.declaration(&target) {
            FactState::Known(DeclarationSignature::Impl {
                associated_bindings,
            }) => associated_bindings.to_vec(),
            FactState::Poisoned(_) => continue,
            FactState::Unperformed => return Ok(false),
            FactState::Known(_) | FactState::NotApplicable => {
                return Err(TraitEnvironmentError::UnexpectedImplSignature(target));
            }
        };
        let module = collection
            .module(owner.module())
            .ok_or(TraitEnvironmentError::UnknownModule(owner.module()))?;
        let source = source_map
            .get(&module.file())
            .copied()
            .ok_or(TraitEnvironmentError::MissingSource(module.file()))?;
        let hir = source
            .hir()
            .ok_or(TraitEnvironmentError::MissingHir(module.file()))?;

        for binding in bindings {
            let check = check_type(collection, signatures, environment, owner, binding.value())?;
            let poison = match check {
                ContractCheck::Nameable => continue,
                ContractCheck::Unnameable => {
                    let CanonicalTarget::Source(binding_id) = binding.declaration() else {
                        unreachable!("source impl has source associated bindings")
                    };
                    let declaration = collection
                        .declaration(*binding_id)
                        .ok_or(TraitEnvironmentError::UnknownSourceDeclaration(*binding_id))?;
                    let item = declaration
                        .item()
                        .ok_or(TraitEnvironmentError::MissingDeclarationItem(*binding_id))?;
                    let ItemKind::AssociatedTypeBinding(value) = hir.item(item).kind() else {
                        return Err(TraitEnvironmentError::WrongDeclarationItem(*binding_id));
                    };
                    let origin = hir.type_ref(value.value).origin();
                    Some(record_public_contract_visibility_violation(
                        diagnostics,
                        source.origin_span(origin).cloned().ok_or(
                            TraitEnvironmentError::MissingOriginSpan {
                                file: source.file(),
                                origin,
                            },
                        )?,
                    )?)
                }
                ContractCheck::Poisoned(poison) => Some(poison),
                ContractCheck::Unperformed => return Ok(false),
            };
            if let Some(poison) = poison {
                poison_dependents(signatures, &dependencies, target.clone(), poison);
                applications::synchronize_implementations(signatures, environment);
            }
            break;
        }
    }
    Ok(true)
}

pub(super) fn validate_public_type_contracts(
    collection: &DeclarationCollection,
    sources: &[SemanticSource<'_>],
    signatures: &mut DeclarationSignatures,
    diagnostics: &mut DiagnosticStore,
    environment: &mut TraitEnvironment,
) -> Result<bool, TraitEnvironmentError> {
    let source_map = sources
        .iter()
        .map(|source| (source.file(), source))
        .collect::<BTreeMap<_, _>>();
    let dependencies = signatures.application_dependencies(collection);
    let mut positions_by_file = BTreeMap::new();

    'declarations: for declaration in collection
        .modules()
        .flat_map(|module| module.declarations())
    {
        let owner = declaration.id();
        if !collection.has_externally_reachable_type_contract(owner) {
            continue;
        }
        let target = CanonicalTarget::Source(owner);
        match signatures.declaration(&target) {
            FactState::Known(_) => {}
            FactState::Poisoned(_) | FactState::NotApplicable => continue,
            FactState::Unperformed => return Ok(false),
        }

        match signatures.type_parameters(&target) {
            FactState::Known(parameters) => {
                for parameter in parameters.iter() {
                    match signatures.generic_parameter(parameter) {
                        FactState::Known(_) => {}
                        FactState::Poisoned(_) => continue 'declarations,
                        FactState::Unperformed => return Ok(false),
                        FactState::NotApplicable => {
                            return Err(TraitEnvironmentError::UnavailableGenericParameter(
                                parameter.clone(),
                            ));
                        }
                    }
                }
            }
            FactState::Poisoned(_) => continue,
            FactState::Unperformed => return Ok(false),
            FactState::NotApplicable => {}
        }
        let module = collection
            .module(owner.module())
            .ok_or(TraitEnvironmentError::UnknownModule(owner.module()))?;
        let source = source_map
            .get(&module.file())
            .copied()
            .ok_or(TraitEnvironmentError::MissingSource(module.file()))?;
        let hir = source
            .hir()
            .ok_or(TraitEnvironmentError::MissingHir(module.file()))?;
        let positions = positions_by_file
            .entry(source.file())
            .or_insert_with(|| positions::contract_positions(hir))
            .get(&declaration.origin())
            .ok_or(TraitEnvironmentError::WrongDeclarationItem(owner))?;

        for &type_ref in positions {
            let (origin, resolved) =
                match signatures.occurrence(TypeOccurrenceId::new(source.file(), type_ref)) {
                    FactState::Known(occurrence) => {
                        (occurrence.origin(), occurrence.resolved().clone())
                    }
                    FactState::Poisoned(_) => continue 'declarations,
                    FactState::Unperformed | FactState::NotApplicable => return Ok(false),
                };
            let check = match resolved {
                ResolvedType::Type(ty) => {
                    check_type(collection, signatures, environment, owner, ty)?
                }
                ResolvedType::Trait(trait_ref) => {
                    check_trait(collection, signatures, environment, owner, &trait_ref)?
                }
            };
            let poison = match check {
                ContractCheck::Nameable => continue,
                ContractCheck::Unnameable => Some(record_public_contract_visibility_violation(
                    diagnostics,
                    source.origin_span(origin).cloned().ok_or(
                        TraitEnvironmentError::MissingOriginSpan {
                            file: source.file(),
                            origin,
                        },
                    )?,
                )?),
                ContractCheck::Poisoned(poison) => Some(poison),
                ContractCheck::Unperformed => return Ok(false),
            };
            if let Some(poison) = poison {
                poison_dependents(signatures, &dependencies, target.clone(), poison);
                if !applications::synchronize_implementations(signatures, environment) {
                    environment.clear_query_caches();
                }
            }
            break;
        }
    }
    Ok(true)
}

fn check_type(
    collection: &DeclarationCollection,
    signatures: &mut DeclarationSignatures,
    environment: &mut TraitEnvironment,
    owner: DefId,
    root: TypeId,
) -> Result<ContractCheck, TraitEnvironmentError> {
    match environment.normalize_for_owner(owner, signatures, root)? {
        TraitNormalization::Normalized(ty) | TraitNormalization::Symbolic(ty) => Ok(
            if first_unnameable_type(collection, signatures.types(), ty)?.is_some() {
                ContractCheck::Unnameable
            } else {
                ContractCheck::Nameable
            },
        ),
        TraitNormalization::Poisoned(poison) => Ok(ContractCheck::Poisoned(poison)),
        TraitNormalization::InvalidArgument(_)
        | TraitNormalization::Unsatisfied(_)
        | TraitNormalization::Ambiguous(_)
        | TraitNormalization::Cyclic(_) => Ok(ContractCheck::Unperformed),
    }
}

fn check_trait(
    collection: &DeclarationCollection,
    signatures: &mut DeclarationSignatures,
    environment: &mut TraitEnvironment,
    owner: DefId,
    root: &TraitRef,
) -> Result<ContractCheck, TraitEnvironmentError> {
    let arguments = signatures
        .types()
        .substitution(root.substitution())?
        .to_vec();
    let mut normalized = Vec::with_capacity(arguments.len());
    for argument in arguments {
        match environment.normalize_for_owner(owner, signatures, argument)? {
            TraitNormalization::Normalized(ty) | TraitNormalization::Symbolic(ty) => {
                normalized.push(ty);
            }
            TraitNormalization::Poisoned(poison) => return Ok(ContractCheck::Poisoned(poison)),
            TraitNormalization::InvalidArgument(_)
            | TraitNormalization::Unsatisfied(_)
            | TraitNormalization::Ambiguous(_)
            | TraitNormalization::Cyclic(_) => return Ok(ContractCheck::Unperformed),
        }
    }
    let substitution = signatures.types_mut().intern_substitution(normalized)?;
    let trait_ref = TraitRef::new(root.declaration().clone(), substitution);
    Ok(
        if first_unnameable_trait(collection, signatures.types(), trait_ref)?.is_some() {
            ContractCheck::Unnameable
        } else {
            ContractCheck::Nameable
        },
    )
}

fn poison_dependents(
    signatures: &mut DeclarationSignatures,
    dependencies: &BTreeMap<CanonicalTarget, BTreeSet<CanonicalTarget>>,
    owner: CanonicalTarget,
    poison: Poison,
) {
    let mut pending = VecDeque::from([owner]);
    while let Some(declaration) = pending.pop_front() {
        if signatures.poison_public_contract(declaration.clone(), poison.clone()) {
            pending.extend(
                dependencies
                    .get(&declaration)
                    .into_iter()
                    .flatten()
                    .cloned(),
            );
        }
    }
}
