use std::collections::{HashMap, HashSet};

use super::{MatchDomains, Possibility};
use crate::inhabitance::{InhabitanceError, InhabitanceFacts, field_type, variant_members};
use crate::{
    CanonicalTarget, DeclarationSignature, DeclarationSignatures, DefId, FactState,
    GenericParameterId, IntrinsicNominal, NominalHead, TypeId, TypeKind,
};

use Possibility::{Impossible, Possible, Unclassified};

// On the three-value chain, a min/max expression in one variable is a clamp.
// Its endpoints also represent a constant when they coincide.
#[derive(Clone, Copy)]
struct Transfer {
    parameter: Option<DefId>,
    low: Possibility,
    high: Possibility,
}

impl Transfer {
    fn constant(value: Possibility) -> Self {
        Self {
            parameter: None,
            low: value,
            high: value,
        }
    }

    fn between(parameter: Option<DefId>, low: Possibility, high: Possibility) -> Self {
        if low == high {
            Self::constant(low)
        } else if parameter.is_some() {
            Self {
                parameter,
                low,
                high,
            }
        } else {
            Self::constant(Unclassified)
        }
    }

    fn apply(self, argument: Self) -> Self {
        Self::between(
            argument.parameter,
            argument.low.clamp(self.low, self.high),
            argument.high.clamp(self.low, self.high),
        )
    }
}

#[derive(Clone, Copy, Eq, Hash, PartialEq)]
enum Term {
    Storage(TypeId),
    Argument(TypeId),
    Declaration(DefId),
    Variant(DefId),
    CatalogVariant(TypeId, usize),
}

#[derive(Clone, Copy)]
enum Fold {
    Product,
    Sum,
}

impl Fold {
    fn evaluate(self, values: impl Iterator<Item = Option<Transfer>>) -> Option<Transfer> {
        let (identity, join): (_, fn(Possibility, Possibility) -> Possibility) = match self {
            Self::Product => (Possible, Possibility::min),
            Self::Sum => (Impossible, Possibility::max),
        };
        let (mut low, mut high) = (identity, identity);
        let mut parameter = None;
        let mut independent = false;
        for value in values {
            let value = value?;
            low = join(low, value.low);
            high = join(high, value.high);
            if let Some(id) = value.parameter {
                independent |= parameter.is_some_and(|previous| previous != id);
                parameter = Some(id);
            }
        }
        Some(Transfer::between(
            parameter.filter(|_| !independent),
            low,
            high,
        ))
    }
}

enum Formula {
    Leaf(Transfer),
    Fold(Fold, Vec<Term>),
    Apply { owner: DefId, inputs: Vec<Term> },
}

impl Formula {
    fn fields(fields: Option<Vec<TypeId>>, child: fn(TypeId) -> Term) -> Self {
        match fields {
            Some(fields) => Self::Fold(Fold::Product, fields.into_iter().map(child).collect()),
            None => Self::Leaf(Transfer::constant(Unclassified)),
        }
    }

    fn inputs(&self) -> &[Term] {
        match self {
            Self::Leaf(_) => &[],
            Self::Fold(_, inputs) | Self::Apply { inputs, .. } => inputs,
        }
    }
}

#[derive(Default)]
pub(super) struct StorageSummaries {
    // A cycle makes its dependent templates ineligible, even when an operand
    // would mask the cycle. A changed-argument cut belongs to the caller's path.
    completed: HashMap<Term, Option<Transfer>>,
}

impl StorageSummaries {
    pub(super) fn possibility(
        &mut self,
        signatures: &DeclarationSignatures,
        facts: &InhabitanceFacts,
        root: TypeId,
    ) -> Result<Possibility, InhabitanceError> {
        let root = Term::Storage(root);
        if !self.completed.contains_key(&root) {
            let frame = |term: Term| -> Result<_, InhabitanceError> {
                Ok((term, term.formula(signatures, facts)?, 0))
            };
            let mut stack = vec![frame(root)?];
            let mut active = HashSet::from([root]);
            while let Some((_, formula, next)) = stack.last_mut() {
                if let Some(&term) = formula.inputs().get(*next) {
                    *next += 1;
                    if !self.completed.contains_key(&term) && active.insert(term) {
                        stack.push(frame(term)?);
                    }
                } else {
                    let (term, formula, _) = stack.pop().expect("current formula");
                    self.completed
                        .insert(term, self.evaluate(formula, signatures));
                    active.remove(&term);
                }
            }
        }
        // An unsubstituted parameter of the enclosing function is a
        // language-level Unknown and therefore possibly inhabited in a match.
        Ok(self.completed[&root].map_or(Unclassified, |transfer| transfer.high))
    }

    fn evaluate(&self, formula: Formula, signatures: &DeclarationSignatures) -> Option<Transfer> {
        let input = |term: &Term| self.completed.get(term).copied().flatten();
        match formula {
            Formula::Leaf(value) => Some(value),
            Formula::Fold(fold, terms) => fold.evaluate(terms.iter().map(input)),
            Formula::Apply { owner, inputs } => {
                let (callee, arguments) = inputs.split_first()?;
                let transfer = input(callee)?;
                let Some(parameter) = transfer.parameter else {
                    return Some(transfer);
                };
                let target = CanonicalTarget::Source(owner);
                let FactState::Known(
                    DeclarationSignature::Struct {
                        generic_parameters, ..
                    }
                    | DeclarationSignature::Enum {
                        generic_parameters, ..
                    },
                ) = signatures.declaration(&target)
                else {
                    return None;
                };
                let index = generic_parameters
                    .iter()
                    .position(|p| *p == GenericParameterId::Source(parameter))?;
                Some(transfer.apply(input(arguments.get(index)?)?))
            }
        }
    }
}

impl Term {
    fn formula(
        self,
        signatures: &DeclarationSignatures,
        facts: &InhabitanceFacts,
    ) -> Result<Formula, InhabitanceError> {
        let constant = |value| Formula::Leaf(Transfer::constant(value));
        let aggregate = |op, parts: &[TypeId], term: fn(TypeId) -> Self| {
            Formula::Fold(op, parts.iter().copied().map(term).collect())
        };
        match self {
            Self::Declaration(id) => match signatures.declaration(&CanonicalTarget::Source(id)) {
                FactState::Known(DeclarationSignature::Struct { storage_fields, .. }) => {
                    let fields = storage_fields
                        .iter()
                        .map(|f| field_type(signatures, f))
                        .collect::<Result<Option<Vec<_>>, _>>()?;
                    Ok(Formula::fields(fields, Self::Storage))
                }
                FactState::Known(DeclarationSignature::Enum { variants, .. }) => {
                    let variants = variants
                        .iter()
                        .map(|v| match v {
                            CanonicalTarget::Source(id) => Ok(Self::Variant(*id)),
                            _ => Err(InhabitanceError::UnexpectedSignature {
                                declaration: v.clone(),
                                expected: "source enum variant",
                            }),
                        })
                        .collect::<Result<_, _>>()?;
                    Ok(Formula::Fold(Fold::Sum, variants))
                }
                _ => Ok(constant(Unclassified)),
            },
            Self::Variant(id) => {
                let fields = variant_members(signatures, &CanonicalTarget::Source(id))?;
                Ok(Formula::fields(fields, Self::Storage))
            }
            Self::CatalogVariant(ty, index) => {
                let variants = closed_catalog_variants(signatures, signatures.types().kind(ty)?)?
                    .expect("catalog variant terms come from an immutable closed enum signature");
                Ok(Formula::fields(
                    variant_members(signatures, &variants[index])?,
                    Self::Argument,
                ))
            }
            Self::Storage(ty) | Self::Argument(ty) => {
                let kind = signatures.types().kind(ty)?;
                if let TypeKind::GenericParameter(GenericParameterId::Source(id)) = kind {
                    return Ok(Formula::Leaf(Transfer::between(
                        Some(*id),
                        Impossible,
                        Possible,
                    )));
                }
                if let Some(value) = MatchDomains::shallow_possibility(signatures, facts, kind) {
                    return Ok(constant(value));
                }
                let child = if matches!(self, Self::Argument(_)) {
                    Self::Argument
                } else {
                    Self::Storage
                };
                Ok(match kind {
                    TypeKind::Tuple(parts) => aggregate(Fold::Product, parts, child),
                    TypeKind::ErrorUnion(parts) => aggregate(Fold::Sum, parts, child),
                    TypeKind::Reference { referent, .. } => {
                        aggregate(Fold::Product, std::slice::from_ref(referent), child)
                    }
                    TypeKind::Nominal {
                        head: NominalHead::Intrinsic(head),
                        substitution,
                    } => {
                        let args = signatures.types().substitution(*substitution)?;
                        match head {
                            IntrinsicNominal::Opt => constant(Possible),
                            IntrinsicNominal::Res => aggregate(Fold::Sum, args, child),
                            IntrinsicNominal::Box | IntrinsicNominal::Own => {
                                aggregate(Fold::Product, args, child)
                            }
                        }
                    }
                    TypeKind::Nominal {
                        head: NominalHead::Declaration(CanonicalTarget::Source(id)),
                        substitution,
                    } if matches!(self, Self::Storage(_)) => {
                        let args = signatures.types().substitution(*substitution)?;
                        let inputs = std::iter::once(Self::Declaration(*id))
                            .chain(args.iter().copied().map(Self::Argument))
                            .collect();
                        Formula::Apply { owner: *id, inputs }
                    }
                    TypeKind::Nominal {
                        head: NominalHead::Declaration(CanonicalTarget::External(_)),
                        ..
                    } => match closed_catalog_variants(signatures, kind)? {
                        Some(variants) => Formula::Fold(
                            Fold::Sum,
                            (0..variants.len())
                                .map(|i| Self::CatalogVariant(ty, i))
                                .collect(),
                        ),
                        None => constant(Unclassified),
                    },
                    // Opening a source nominal in an actual argument could
                    // re-enter a head hidden by an intervening declaration.
                    _ => constant(Unclassified),
                })
            }
        }
    }
}

// With no formal or actual parameters, a trusted enum's fields do not depend
// on the source path that reached it. Recursive members still take the cycle cut.
fn closed_catalog_variants<'a>(
    signatures: &'a DeclarationSignatures,
    kind: &TypeKind,
) -> Result<Option<&'a [CanonicalTarget]>, InhabitanceError> {
    let TypeKind::Nominal {
        head: NominalHead::Declaration(owner @ CanonicalTarget::External(_)),
        substitution,
    } = kind
    else {
        return Ok(None);
    };
    if signatures.types().substitution(*substitution)?.is_empty()
        && let FactState::Known(DeclarationSignature::Enum {
            generic_parameters,
            variants,
        }) = signatures.declaration(owner)
        && generic_parameters.is_empty()
    {
        return Ok(Some(variants));
    }
    Ok(None)
}
