use std::collections::{HashMap, HashSet};

use super::*;
use crate::diagnostic::record_type_error;
use crate::{
    EnumVariantPayloadSignature, IntrinsicNominal, NominalHead, SubstId, TypeKind, TypeStoreError,
};

mod projections;
mod summary;

struct Definition {
    target: CanonicalTarget,
    parameters: Box<[GenericParameterId]>,
    edges: Vec<Edge>,
    projections: Vec<(usize, TypeId)>,
}

#[derive(Clone, Copy)]
struct Edge {
    site: usize,
    target: usize,
    arguments: SubstId,
}

struct Storage {
    owner: usize,
    member: CanonicalTarget,
    position: usize,
    ty: TypeId,
}

#[derive(Default)]
struct Layout {
    definitions: Vec<Definition>,
    index: HashMap<CanonicalTarget, usize>,
    storage: Vec<Storage>,
    stored: HashSet<GenericParameterId>,
}

impl Layout {
    fn collect(signatures: &DeclarationSignatures) -> Option<Self> {
        let mut layout = Self::default();
        'declarations: for (target, fact) in signatures.declarations() {
            let SemanticFact::Known(
                DeclarationSignature::Struct {
                    generic_parameters,
                    storage_fields: members,
                    ..
                }
                | DeclarationSignature::Enum {
                    generic_parameters,
                    variants: members,
                },
            ) = fact
            else {
                continue;
            };
            if matches!(signatures.declaration(target), FactState::Poisoned(_)) {
                continue;
            }
            let owner = layout.definitions.len();
            let start = layout.storage.len();
            for member in members {
                if !layout.collect_member(signatures, owner, member)? {
                    // Type-position errors take precedence over layout for
                    // this declaration, even if an earlier field is recursive.
                    layout.storage.truncate(start);
                    continue 'declarations;
                }
            }

            layout.index.insert(target.clone(), owner);
            layout.definitions.push(Definition {
                target: target.clone(),
                parameters: generic_parameters.clone(),
                edges: Vec::new(),
                projections: Vec::new(),
            });
        }
        Some(layout)
    }

    fn collect_member(
        &mut self,
        signatures: &DeclarationSignatures,
        owner: usize,
        member: &CanonicalTarget,
    ) -> Option<bool> {
        use EnumVariantPayloadSignature as Payload;

        let types = match signatures.declaration(member) {
            FactState::Known(DeclarationSignature::Field { ty, .. }) => std::slice::from_ref(ty),
            FactState::Known(DeclarationSignature::EnumVariant { payload, .. }) => match payload {
                Payload::Absent => return Some(true),
                Payload::Tuple(types) => types.as_ref(),
                Payload::Named(fields) => {
                    for field in fields {
                        if !self.collect_member(signatures, owner, field)? {
                            return Some(false);
                        }
                    }
                    return Some(true);
                }
            },
            FactState::Poisoned(_) => return Some(false),
            FactState::Unperformed | FactState::NotApplicable | FactState::Known(_) => return None,
        };
        self.storage
            .extend(types.iter().enumerate().map(|(position, &ty)| Storage {
                owner,
                member: member.clone(),
                position,
                ty,
            }));
        Some(true)
    }

    fn primary(
        &self,
        cyclic: &[bool],
        collection: &DeclarationCollection,
        sources: &[SemanticSource<'_>],
    ) -> Result<Option<(DefId, SourceSpan)>, TraitEnvironmentError> {
        let by_file = sources
            .iter()
            .map(|s| (s.file(), s))
            .collect::<BTreeMap<_, _>>();
        let mut positions = BTreeMap::new();
        let mut primary: Option<(DefId, SourceSpan)> = None;
        for (field, &on_cycle) in self.storage.iter().zip(cyclic) {
            if !on_cycle {
                continue;
            }
            let (CanonicalTarget::Source(member), CanonicalTarget::Source(owner)) =
                (&field.member, &self.definitions[field.owner].target)
            else {
                continue;
            };
            let declaration = collection
                .declaration(*member)
                .ok_or(TraitEnvironmentError::UnknownSourceDeclaration(*member))?;
            let file = collection
                .module(member.module())
                .ok_or(TraitEnvironmentError::UnknownModule(member.module()))?
                .file();
            let source = by_file
                .get(&file)
                .ok_or(TraitEnvironmentError::MissingSource(file))?;
            let hir = source
                .hir()
                .ok_or(TraitEnvironmentError::MissingHir(file))?;
            let ty = positions
                .entry(file)
                .or_insert_with(|| positions::contract_positions(hir))
                .get(&declaration.origin())
                .and_then(|types| types.get(field.position))
                .ok_or(TraitEnvironmentError::WrongDeclarationItem(*member))?;
            let origin = hir.type_ref(*ty).origin();
            let span = source
                .origin_span(origin)
                .ok_or(TraitEnvironmentError::MissingOriginSpan { file, origin })?;
            if primary.as_ref().is_none_or(|(_, previous)| {
                (span.source(), span.file_span().range().start())
                    < (previous.source(), previous.file_span().range().start())
            }) {
                primary = Some((*owner, span.clone()));
            }
        }
        Ok(primary)
    }
}

pub(super) fn validate(
    collection: &DeclarationCollection,
    sources: &[SemanticSource<'_>],
    signatures: &mut DeclarationSignatures,
    diagnostics: &mut DiagnosticStore,
    environment: &mut TraitEnvironment,
) -> Result<bool, TraitEnvironmentError> {
    let Some(mut layout) = Layout::collect(signatures) else {
        return Ok(false);
    };
    if layout.storage.is_empty() {
        return Ok(true);
    }

    layout.summarize(signatures.types())?;
    let mut cyclic = vec![false; layout.storage.len()];
    let ranks = layout.classify(&mut cyclic);
    if ranks.iter().any(Option::is_some)
        && !layout.check_projections(signatures, environment, &ranks, &mut cyclic)?
    {
        return Ok(false);
    }
    if !cyclic.iter().any(|&value| value) {
        return Ok(true);
    }

    let Some((owner, span)) = layout.primary(&cyclic, collection, sources)? else {
        return Ok(false);
    };
    let name = collection
        .declaration(owner)
        .and_then(|d| d.name())
        .ok_or(TraitEnvironmentError::UnknownSourceDeclaration(owner))?;
    let poison = record_type_error(
        diagnostics,
        "TYPE_RECURSIVE_LAYOUT_REQUIRES_INDIRECTION",
        format!(
            "type '{}' has a recursive layout; add indirection such as Box",
            name.text()
        ),
        span,
        BTreeMap::new(),
    )?;
    let roots = layout
        .storage
        .iter()
        .zip(cyclic)
        .filter(|(_, on_cycle)| *on_cycle)
        .map(|(field, _)| {
            (
                layout.definitions[field.owner].target.clone(),
                poison.clone(),
            )
        });
    let dependencies = signatures.application_dependencies(collection);
    applications::propagate_poison(signatures, &dependencies, roots);
    if !applications::synchronize_implementations(signatures, environment) {
        environment.clear_query_caches();
    }
    Ok(true)
}
