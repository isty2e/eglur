use std::collections::{HashMap, HashSet};

use super::{MatchDomains, Possibility};
use crate::inhabitance::{InhabitanceError, InhabitanceFacts, field_type, variant_members};
use crate::{
    CanonicalTarget, DeclarationSignature, DeclarationSignatures, DefId, FactState,
    GenericParameterId, IntrinsicNominal, NominalHead, TypeId, TypeKind,
};

use Possibility::{Impossible, Possible, Unclassified};

mod homogeneous;
use homogeneous::HomogeneousFolds;

// On the three-value chain, a min/max expression in one variable is a clamp.
// Its endpoints also represent a constant when they coincide.
#[derive(Clone, Copy, Eq, PartialEq)]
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
enum TypeContext {
    Storage,
    Argument,
    Catalog,
}

#[derive(Clone, Copy)]
enum CatalogView {
    Opaque,
    Expanded,
}

#[derive(Clone, Copy, Eq, Hash, PartialEq)]
enum Term {
    Type(TypeId, TypeContext),
    Declaration(DefId),
    Variant(DefId),
    CatalogVariant(TypeId, usize),
}

#[derive(Clone, Copy, Eq, PartialEq)]
enum Fold {
    Product,
    Sum,
}

impl Fold {
    fn identity(self) -> Possibility {
        match self {
            Self::Product => Possible,
            Self::Sum => Impossible,
        }
    }

    fn absorbing(self) -> Possibility {
        match self {
            Self::Product => Impossible,
            Self::Sum => Possible,
        }
    }

    fn combine(self, left: Possibility, right: Possibility) -> Possibility {
        match self {
            Self::Product => left.min(right),
            Self::Sum => left.max(right),
        }
    }

    fn evaluate(self, values: impl Iterator<Item = Option<Transfer>>) -> Option<Transfer> {
        let (mut low, mut high) = (self.identity(), self.identity());
        let mut parameter = None;
        let mut independent = false;
        for value in values {
            let value = value?;
            low = self.combine(low, value.low);
            high = self.combine(high, value.high);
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
    CatalogFact(Term),
}

impl Formula {
    fn fields(fields: Option<Vec<TypeId>>, context: TypeContext) -> Self {
        match fields {
            Some(fields) => Self::Fold(
                Fold::Product,
                fields
                    .into_iter()
                    .map(|ty| Term::Type(ty, context))
                    .collect(),
            ),
            None => Self::Leaf(Transfer::constant(Unclassified)),
        }
    }

    fn inputs(&self) -> &[Term] {
        match self {
            Self::Leaf(_) => &[],
            Self::Fold(_, inputs) | Self::Apply { inputs, .. } => inputs,
            Self::CatalogFact(term) => std::slice::from_ref(term),
        }
    }
}

#[derive(Default)]
pub(super) struct StorageSummaries {
    // A changed-argument source cut belongs to the caller's path. A catalog
    // payload and a source argument with the same TypeId have distinct terms.
    completed: HashMap<Term, Option<Transfer>>,
    // A closed enum can change which parameter a unary summary depends on.
    // Keep the source-only transfer if it differs, until actuals are applied.
    opaque_overrides: HashMap<Term, Option<Transfer>>,
    homogeneous: HomogeneousFolds,
}

impl StorageSummaries {
    pub(super) fn possibility(
        &mut self,
        signatures: &DeclarationSignatures,
        facts: &InhabitanceFacts,
        root: TypeId,
    ) -> Result<Possibility, InhabitanceError> {
        let root = Term::Type(root, TypeContext::Storage);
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
                    self.complete(term, &formula, signatures);
                    active.remove(&term);
                }
            }
        }
        // An unsubstituted parameter of the enclosing function is a
        // language-level Unknown and therefore possibly inhabited in a match.
        let expanded = self.completed[&root].map_or(Unclassified, |transfer| transfer.high);
        if let Some(Some(opaque)) = self.opaque_overrides.get(&root)
            && opaque.high != Unclassified
        {
            debug_assert!(expanded == Unclassified || expanded == opaque.high);
            return Ok(opaque.high);
        }
        Ok(if expanded == Unclassified {
            self.homogeneous.at_root(root)
        } else {
            expanded
        })
    }

    fn complete(&mut self, term: Term, formula: &Formula, signatures: &DeclarationSignatures) {
        let expanded = self.evaluate(formula, signatures, CatalogView::Expanded);
        if matches!(formula, Formula::CatalogFact(_))
            || (!self.opaque_overrides.is_empty()
                && formula
                    .inputs()
                    .iter()
                    .any(|t| self.opaque_overrides.contains_key(t)))
        {
            let opaque = self.evaluate(formula, signatures, CatalogView::Opaque);
            if opaque != expanded {
                self.opaque_overrides.insert(term, opaque);
            }
        }
        self.homogeneous
            .complete(term, formula, expanded, &self.completed, signatures);
        self.completed.insert(term, expanded);
    }

    fn evaluate(
        &self,
        formula: &Formula,
        signatures: &DeclarationSignatures,
        catalog: CatalogView,
    ) -> Option<Transfer> {
        let input = |term: &Term| {
            if let CatalogView::Opaque = catalog
                && let Some(value) = self.opaque_overrides.get(term)
            {
                return *value;
            }
            self.completed.get(term).copied().flatten()
        };
        match formula {
            Formula::Leaf(value) => Some(*value),
            Formula::Fold(fold, terms) => fold.evaluate(terms.iter().map(input)),
            // Catalog terms cannot reach source terms, so this proof has finished.
            // Its cycle cut leaves just this operand unknown in the source.
            Formula::CatalogFact(term) => Some(match catalog {
                CatalogView::Opaque => Transfer::constant(Unclassified),
                CatalogView::Expanded => {
                    self.completed[term].unwrap_or(Transfer::constant(Unclassified))
                }
            }),
            Formula::Apply { owner, inputs } => {
                let (callee, arguments) = inputs.split_first()?;
                let transfer = input(callee)?;
                let Some(parameter) = transfer.parameter else {
                    return Some(transfer);
                };
                let index = storage_parameters(signatures, *owner)?
                    .iter()
                    .position(|p| *p == GenericParameterId::Source(parameter))?;
                Some(transfer.apply(input(arguments.get(index)?)?))
            }
        }
    }
}

fn storage_parameters(
    signatures: &DeclarationSignatures,
    owner: DefId,
) -> Option<&[GenericParameterId]> {
    match signatures.declaration(&CanonicalTarget::Source(owner)) {
        FactState::Known(
            DeclarationSignature::Struct {
                generic_parameters, ..
            }
            | DeclarationSignature::Enum {
                generic_parameters, ..
            },
        ) => Some(generic_parameters),
        _ => None,
    }
}

impl Term {
    fn formula(
        self,
        signatures: &DeclarationSignatures,
        facts: &InhabitanceFacts,
    ) -> Result<Formula, InhabitanceError> {
        let constant = |value| Formula::Leaf(Transfer::constant(value));
        match self {
            Self::Declaration(id) => match signatures.declaration(&CanonicalTarget::Source(id)) {
                FactState::Known(DeclarationSignature::Struct { storage_fields, .. }) => {
                    let fields = storage_fields
                        .iter()
                        .map(|f| field_type(signatures, f))
                        .collect::<Result<Option<Vec<_>>, _>>()?;
                    Ok(Formula::fields(fields, TypeContext::Storage))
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
                Ok(Formula::fields(fields, TypeContext::Storage))
            }
            Self::CatalogVariant(ty, index) => {
                let variants = closed_catalog_variants(signatures, signatures.types().kind(ty)?)?
                    .expect("catalog variant terms come from an immutable closed enum signature");
                Ok(Formula::fields(
                    variant_members(signatures, &variants[index])?,
                    TypeContext::Catalog,
                ))
            }
            Self::Type(ty, context) => {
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
                let aggregate = |op, parts: &[TypeId]| {
                    Formula::Fold(
                        op,
                        parts.iter().map(|&ty| Self::Type(ty, context)).collect(),
                    )
                };
                Ok(match kind {
                    TypeKind::Tuple(parts) => aggregate(Fold::Product, parts),
                    TypeKind::ErrorUnion(parts) => aggregate(Fold::Sum, parts),
                    TypeKind::Reference { referent, .. } => {
                        aggregate(Fold::Product, std::slice::from_ref(referent))
                    }
                    TypeKind::Nominal {
                        head: NominalHead::Intrinsic(head),
                        substitution,
                    } => {
                        let args = signatures.types().substitution(*substitution)?;
                        match head {
                            IntrinsicNominal::Opt => constant(Possible),
                            IntrinsicNominal::Res => aggregate(Fold::Sum, args),
                            IntrinsicNominal::Box | IntrinsicNominal::Own => {
                                aggregate(Fold::Product, args)
                            }
                        }
                    }
                    TypeKind::Nominal {
                        head: NominalHead::Declaration(CanonicalTarget::Source(id)),
                        substitution,
                    } if context == TypeContext::Storage => {
                        let args = signatures.types().substitution(*substitution)?;
                        let inputs = std::iter::once(Self::Declaration(*id))
                            .chain(args.iter().map(|&ty| Self::Type(ty, TypeContext::Argument)))
                            .collect();
                        Formula::Apply { owner: *id, inputs }
                    }
                    TypeKind::Nominal {
                        head: NominalHead::Declaration(CanonicalTarget::External(_)),
                        ..
                    } => match closed_catalog_variants(signatures, kind)? {
                        Some(_) if context != TypeContext::Catalog => {
                            Formula::CatalogFact(Self::Type(ty, TypeContext::Catalog))
                        }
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
