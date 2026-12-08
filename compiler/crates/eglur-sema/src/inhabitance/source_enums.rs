use std::collections::{HashMap, HashSet, hash_map::Entry};
use std::rc::Rc;

use super::*;
use crate::DefId;

pub(crate) struct SourceEnumDomain {
    possible: usize,
    impossible: HashSet<DefId>,
    unclassified: HashSet<DefId>,
}

impl SourceEnumDomain {
    pub(crate) fn possible(&self) -> usize {
        self.possible
    }

    pub(crate) fn is_impossible(&self, variant: &CanonicalTarget) -> bool {
        matches!(variant, CanonicalTarget::Source(id) if self.impossible.contains(id))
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
            possible: variants.len() - impossible.len(),
            impossible,
            unclassified,
        }))
    }
}

#[derive(Default)]
pub(crate) struct SourceEnumDomains(HashMap<TypeId, Option<Rc<SourceEnumDomain>>>);

impl SourceEnumDomains {
    pub(crate) fn get(
        &mut self,
        signatures: &DeclarationSignatures,
        ty: TypeId,
    ) -> Result<Option<Rc<SourceEnumDomain>>, InhabitanceError> {
        Ok(self
            .inventory(signatures, ty)?
            .filter(|d| d.unclassified.is_empty()))
    }

    pub(crate) fn selected(
        &mut self,
        signatures: &DeclarationSignatures,
        ty: TypeId,
        variant: &CanonicalTarget,
    ) -> Result<Option<match_domains::Possibility>, InhabitanceError> {
        use match_domains::Possibility;
        let CanonicalTarget::Source(id) = variant else {
            return Ok(None);
        };
        Ok(self.inventory(signatures, ty)?.map(|domain| {
            if domain.impossible.contains(id) {
                Possibility::Impossible
            } else if domain.unclassified.contains(id) {
                Possibility::Unclassified
            } else {
                Possibility::Possible
            }
        }))
    }

    fn inventory(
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
