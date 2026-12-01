use std::collections::HashMap;
use std::rc::Rc;

use super::source_enums::{SourceEnumDomain, SourceEnumDomains};
use super::*;

/// Unclassified types are outside the bounded match analysis. A classified
/// generic parameter, on the other hand, is possibly inhabited by definition.
#[derive(Clone, Copy, Eq, Ord, PartialEq, PartialOrd)]
pub(crate) enum Possibility {
    Impossible,
    Unclassified,
    Possible,
}

pub(crate) enum PayloadDomain {
    Value(Possibility),
    Option { some: Possibility },
    Source(Rc<SourceEnumDomain>),
}

impl PayloadDomain {
    pub(crate) fn possibility(&self) -> Possibility {
        match self {
            Self::Value(value) => *value,
            Self::Option { .. } => Possibility::Possible,
            Self::Source(domain) if domain.possible() == 0 => Possibility::Impossible,
            Self::Source(_) => Possibility::Possible,
        }
    }
}

#[derive(Default)]
pub(crate) struct MatchDomains {
    pub(crate) source_enums: SourceEnumDomains,
    possibilities: HashMap<(TypeId, StorageDepth), Possibility>,
}

#[derive(Clone, Copy, Eq, Hash, PartialEq)]
enum StorageDepth {
    Open,
    Field,
}

impl MatchDomains {
    pub(crate) fn payload(
        &mut self,
        signatures: &mut DeclarationSignatures,
        facts: &InhabitanceFacts,
        ty: TypeId,
    ) -> Result<PayloadDomain, InhabitanceError> {
        if let TypeKind::Nominal {
            head: NominalHead::Intrinsic(IntrinsicNominal::Opt),
            substitution,
        } = signatures.types().kind(ty)?
        {
            let some = signatures.types().substitution(*substitution)?[0];
            return Ok(PayloadDomain::Option {
                some: self.possibility(signatures, facts, some, StorageDepth::Open)?,
            });
        }
        if let Some(domain) = self.source_enums.get(signatures, ty)? {
            return Ok(PayloadDomain::Source(domain));
        }
        Ok(PayloadDomain::Value(self.possibility(
            signatures,
            facts,
            ty,
            StorageDepth::Open,
        )?))
    }

    fn possibility(
        &mut self,
        signatures: &mut DeclarationSignatures,
        facts: &InhabitanceFacts,
        root: TypeId,
        storage: StorageDepth,
    ) -> Result<Possibility, InhabitanceError> {
        if let Some(&fact) = self.possibilities.get(&(root, storage)) {
            return Ok(fact);
        }
        // Transparent edges lead to existing canonical subterms. Only the outer
        // storage declaration can introduce instantiated field types.
        let mut pending = vec![(root, false)];
        while let Some((ty, children_ready)) = pending.pop() {
            if self.possibilities.contains_key(&(ty, storage)) {
                continue;
            }
            let kind = signatures.types().kind(ty)?;
            let parts = match kind {
                TypeKind::Tuple(parts) => Some((parts.as_ref(), false)),
                TypeKind::ErrorUnion(parts) => Some((parts.as_ref(), true)),
                TypeKind::Reference { referent, .. } => {
                    Some((std::slice::from_ref(referent), false))
                }
                TypeKind::Nominal {
                    head: NominalHead::Intrinsic(head),
                    substitution,
                } => match head {
                    IntrinsicNominal::Opt => None,
                    IntrinsicNominal::Res => {
                        Some((signatures.types().substitution(*substitution)?, true))
                    }
                    IntrinsicNominal::Own | IntrinsicNominal::Box => {
                        Some((signatures.types().substitution(*substitution)?, false))
                    }
                },
                _ => None,
            };
            let fact = if let Some((parts, sum)) = parts {
                if !children_ready {
                    pending.push((ty, true));
                    pending.extend(parts.iter().map(|part| (*part, false)));
                    continue;
                }
                let values = parts.iter().map(|&p| self.possibilities[&(p, storage)]);
                if sum {
                    values.max().unwrap_or(Possibility::Impossible)
                } else {
                    values.min().unwrap_or(Possibility::Possible)
                }
            } else {
                match kind {
                    TypeKind::Nominal {
                        head: NominalHead::Intrinsic(IntrinsicNominal::Opt),
                        ..
                    } => Possibility::Possible,
                    TypeKind::Nominal {
                        head: NominalHead::Declaration(target @ CanonicalTarget::External(id)),
                        ..
                    } if matches!(
                        facts.trusted.get(id),
                        Some(NominalInhabitanceRule::Inhabited)
                    ) && !matches!(
                        signatures.declaration(target),
                        FactState::Known(DeclarationSignature::Enum { .. })
                    ) =>
                    {
                        Possibility::Possible
                    }
                    _ => match Inhabitance::terminal(kind) {
                        Some(Inhabitance::Uninhabited) => Possibility::Impossible,
                        Some(_) => Possibility::Possible,
                        None => match self.source_enums.get(signatures, ty)? {
                            Some(domain) if domain.possible() == 0 => Possibility::Impossible,
                            Some(_) => Possibility::Possible,
                            None if storage == StorageDepth::Open => {
                                self.stored_product(signatures, facts, ty)?
                            }
                            None => Possibility::Unclassified,
                        },
                    },
                }
            };
            self.possibilities.insert((ty, storage), fact);
        }
        Ok(self.possibilities[&(root, storage)])
    }

    fn stored_product(
        &mut self,
        signatures: &mut DeclarationSignatures,
        facts: &InhabitanceFacts,
        ty: TypeId,
    ) -> Result<Possibility, InhabitanceError> {
        let TypeKind::Nominal {
            head: NominalHead::Declaration(owner @ CanonicalTarget::Source(_)),
            substitution,
        } = signatures.types().kind(ty)?
        else {
            return Ok(Possibility::Unclassified);
        };
        let FactState::Known(DeclarationSignature::Struct {
            generic_parameters,
            storage_fields,
            ..
        }) = signatures.declaration(owner)
        else {
            return Ok(Possibility::Unclassified);
        };
        let replacements = parameter_replacements(
            owner,
            generic_parameters,
            signatures.types().substitution(*substitution)?,
        )?;
        let fields = storage_fields
            .iter()
            .map(|f| field_type(signatures, f))
            .collect::<Result<Vec<_>, _>>()?;
        let mut product = Possibility::Possible;
        for template in fields {
            let field = if let Some(template) = template {
                let ty = signatures.types_mut().substitute(template, &replacements)?;
                self.possibility(signatures, facts, ty, StorageDepth::Field)?
            } else {
                Possibility::Unclassified
            };
            product = product.min(field);
            if product == Possibility::Impossible {
                break;
            }
        }
        Ok(product)
    }
}
