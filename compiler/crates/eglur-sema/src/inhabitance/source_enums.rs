use std::collections::{HashMap, HashSet, hash_map::Entry};
use std::rc::Rc;

use super::*;
use crate::DefId;

pub(crate) struct SourceEnumDomain {
    pub(super) variant_count: usize,
    pub(super) product_parameters: BTreeMap<GenericParameterId, TypeId>,
    impossible: HashSet<DefId>,
    unclassified: HashSet<DefId>,
}

impl SourceEnumDomain {
    pub(crate) fn possible(&self) -> usize {
        self.variant_count - self.impossible.len()
    }

    pub(crate) fn is_impossible(&self, variant: &CanonicalTarget) -> bool {
        matches!(variant, CanonicalTarget::Source(id) if self.impossible.contains(id))
    }

    pub(super) fn selected(&self, id: DefId) -> match_domains::Possibility {
        use match_domains::Possibility;
        if self.impossible.contains(&id) {
            Possibility::Impossible
        } else if self.unclassified.contains(&id) {
            Possibility::Unclassified
        } else {
            Possibility::Possible
        }
    }

    fn from_signature(
        signatures: &DeclarationSignatures,
        owner: &CanonicalTarget,
        arguments: &[TypeId],
    ) -> Result<Option<Self>, InhabitanceError> {
        let FactState::Known(DeclarationSignature::Enum {
            generic_parameters,
            variants,
        }) = signatures.declaration(owner)
        else {
            return Ok(None);
        };
        let replacements = parameter_replacements(owner, generic_parameters, arguments)?;
        let mut impossible = HashSet::new();
        let mut unclassified = HashSet::new();
        for variant in variants {
            let Some(members) = variant_members(signatures, variant)? else {
                return Ok(None);
            };
            let mut empty = false;
            let mut needs_graph = false;
            for member in members {
                let mut kind = signatures.types().kind(member)?;
                if let TypeKind::GenericParameter(parameter) = kind
                    && let Some(&actual) = replacements.get(parameter)
                {
                    kind = signatures.types().kind(actual)?;
                }
                match Inhabitance::terminal(kind) {
                    Some(Inhabitance::Uninhabited) => empty = true,
                    Some(Inhabitance::Unknown | Inhabitance::Inhabited) => {}
                    None => needs_graph = true,
                }
            }
            if empty || needs_graph {
                let CanonicalTarget::Source(id) = variant else {
                    return Err(InhabitanceError::UnexpectedSignature {
                        declaration: variant.clone(),
                        expected: "source enum variant",
                    });
                };
                if empty {
                    impossible.insert(*id);
                } else {
                    // Recursive payloads need their enclosing nominal context.
                    unclassified.insert(*id);
                }
            }
        }
        Ok(Some(Self {
            variant_count: variants.len(),
            product_parameters: if unclassified.is_empty() {
                BTreeMap::new()
            } else {
                replacements
            },
            impossible,
            unclassified,
        }))
    }
}

#[derive(Default)]
pub(crate) struct SourceEnumDomains(HashMap<TypeId, Option<Rc<SourceEnumDomain>>>);

impl SourceEnumDomains {
    pub(super) fn has_possible_variant(
        &mut self,
        signatures: &DeclarationSignatures,
        ty: TypeId,
    ) -> Result<bool, InhabitanceError> {
        Ok(self
            .inventory(signatures, ty)?
            .is_some_and(|d| d.possible() > d.unclassified.len()))
    }

    pub(crate) fn get(
        &mut self,
        signatures: &DeclarationSignatures,
        ty: TypeId,
    ) -> Result<Option<Rc<SourceEnumDomain>>, InhabitanceError> {
        Ok(self
            .inventory(signatures, ty)?
            .filter(|d| d.unclassified.is_empty()))
    }

    pub(super) fn inventory(
        &mut self,
        signatures: &DeclarationSignatures,
        ty: TypeId,
    ) -> Result<Option<Rc<SourceEnumDomain>>, InhabitanceError> {
        let TypeKind::Nominal {
            head: NominalHead::Declaration(owner @ CanonicalTarget::Source(_)),
            substitution,
        } = signatures.types().kind(ty)?
        else {
            return Ok(None);
        };
        let domain = match self.0.entry(ty) {
            Entry::Occupied(entry) => entry.into_mut(),
            Entry::Vacant(entry) => {
                let arguments = signatures.types().substitution(*substitution)?;
                entry.insert(
                    SourceEnumDomain::from_signature(signatures, owner, arguments)?.map(Rc::new),
                )
            }
        };
        Ok(domain.clone())
    }
}
