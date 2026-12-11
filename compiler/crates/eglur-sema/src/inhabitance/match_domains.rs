use std::collections::HashMap;
use std::rc::Rc;

use super::source_enums::{SourceEnumDomain, SourceEnumDomains};
use super::*;

mod storage_summaries;
use storage_summaries::StorageSummaries;

/// Unclassified types are outside the bounded match analysis. A classified
/// generic parameter, on the other hand, is possibly inhabited by definition.
#[derive(Clone, Copy, Eq, Ord, PartialEq, PartialOrd)]
pub(crate) enum Possibility {
    Impossible,
    Unclassified,
    Possible,
}

#[derive(Clone)]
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
    selected_products: HashMap<(TypeId, crate::DefId, bool), (Possibility, bool)>,
    possibilities: HashMap<(TypeId, StorageDepth), Possibility>,
    summaries: StorageSummaries,
}

#[derive(Clone, Copy, Eq, Hash, PartialEq)]
enum StorageDepth {
    Open,
    GenericStruct,
    GenericEnum,
}

impl MatchDomains {
    /// Classify the written constructor without promoting its siblings to a
    /// complete coverage domain.
    pub(crate) fn selected_source_variant(
        &mut self,
        signatures: &mut DeclarationSignatures,
        facts: &InhabitanceFacts,
        ty: TypeId,
        variant: &CanonicalTarget,
        analyze: bool,
    ) -> Result<Option<(Possibility, bool)>, InhabitanceError> {
        let CanonicalTarget::Source(id) = variant else {
            return Ok(None);
        };
        let Some(domain) = self.source_enums.inventory(signatures, ty)? else {
            return Ok(None);
        };
        match domain.selected(*id) {
            Possibility::Possible => return Ok(Some((Possibility::Possible, false))),
            Possibility::Impossible => {
                return Ok(Some(if analyze {
                    (Possibility::Impossible, true)
                } else {
                    (Possibility::Unclassified, false)
                }));
            }
            Possibility::Unclassified => {}
        }
        let key = (ty, *id, analyze);
        if let Some(&result) = self.selected_products.get(&key) {
            return Ok(Some(result));
        }
        let Some(members) = variant_members(signatures, variant)? else {
            return Ok(Some((Possibility::Unclassified, false)));
        };

        let mut product = Possibility::Possible;
        let mut used = false;
        for field in members {
            let (field, storage) = if domain.product_parameters.is_empty() {
                (field, StorageDepth::Open)
            } else {
                // The owner already consumed the generic expansion on this path.
                (
                    signatures
                        .types_mut()
                        .substitute(field, &domain.product_parameters)?,
                    StorageDepth::GenericEnum,
                )
            };
            let (part, analyzed) = self.residual_at(signatures, facts, field, analyze, storage)?;
            product = product.min(part);
            used |= analyzed;
            if product == Possibility::Impossible {
                break;
            }
        }
        if domain.variant_count == 1 && analyze && product == Possibility::Unclassified {
            product = self.possibility(signatures, facts, ty)?;
        }
        self.selected_products.insert(key, (product, used));
        Ok(Some((product, used)))
    }

    /// Shallow payloads retain their ordinary coverage even in a profile without
    /// structural inhabitance. Excluding a constructor requires that analysis.
    pub(crate) fn residual_head(
        &mut self,
        signatures: &mut DeclarationSignatures,
        facts: &InhabitanceFacts,
        ty: TypeId,
        analyze: bool,
    ) -> Result<(Possibility, bool), InhabitanceError> {
        self.residual_at(signatures, facts, ty, analyze, StorageDepth::Open)
    }

    fn residual_at(
        &mut self,
        signatures: &mut DeclarationSignatures,
        facts: &InhabitanceFacts,
        ty: TypeId,
        analyze: bool,
        storage: StorageDepth,
    ) -> Result<(Possibility, bool), InhabitanceError> {
        let kind = signatures.types().kind(ty)?;
        if Self::shallow_possibility(signatures, facts, kind) == Some(Possibility::Possible) {
            return Ok((Possibility::Possible, false));
        }
        if analyze {
            let fact = if storage == StorageDepth::Open {
                self.possibility(signatures, facts, ty)?
            } else {
                self.graph_possibility(signatures, facts, ty, storage)?
            };
            Ok((fact, true))
        } else {
            Ok((Possibility::Unclassified, false))
        }
    }

    fn shallow_possibility(
        signatures: &DeclarationSignatures,
        facts: &InhabitanceFacts,
        kind: &TypeKind,
    ) -> Option<Possibility> {
        match kind {
            TypeKind::Nominal {
                head: NominalHead::Intrinsic(IntrinsicNominal::Opt),
                ..
            } => Some(Possibility::Possible),
            TypeKind::Nominal {
                head: NominalHead::Declaration(target @ CanonicalTarget::External(id)),
                ..
            } if matches!(
                signatures.declaration(target),
                FactState::Known(DeclarationSignature::Nominal { .. })
            ) && matches!(
                facts.trusted.get(id),
                None | Some(NominalInhabitanceRule::Unknown | NominalInhabitanceRule::Inhabited)
            ) =>
            {
                Some(Possibility::Possible)
            }
            _ => Inhabitance::terminal(kind).map(|fact| match fact {
                Inhabitance::Uninhabited => Possibility::Impossible,
                Inhabitance::Inhabited | Inhabitance::Unknown => Possibility::Possible,
            }),
        }
    }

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
                some: self.possibility(signatures, facts, some)?,
            });
        }
        if let Some(domain) = self.source_enums.get(signatures, ty)? {
            return Ok(PayloadDomain::Source(domain));
        }
        Ok(PayloadDomain::Value(
            self.possibility(signatures, facts, ty)?,
        ))
    }

    fn possibility(
        &mut self,
        signatures: &mut DeclarationSignatures,
        facts: &InhabitanceFacts,
        root: TypeId,
    ) -> Result<Possibility, InhabitanceError> {
        let prior = self.graph_possibility(signatures, facts, root, StorageDepth::Open)?;
        if prior == Possibility::Unclassified {
            return self.summaries.possibility(signatures, facts, root);
        }
        Ok(prior)
    }

    fn graph_possibility(
        &mut self,
        signatures: &mut DeclarationSignatures,
        facts: &InhabitanceFacts,
        root: TypeId,
        storage: StorageDepth,
    ) -> Result<Possibility, InhabitanceError> {
        if let Some(&fact) = self.possibilities.get(&(root, storage)) {
            return Ok(fact);
        }
        if let Some(value) =
            Self::shallow_possibility(signatures, facts, signatures.types().kind(root)?)
        {
            return Ok(value);
        }
        let mut graph = PayloadGraph::new(&self.possibilities);
        let root = graph.node(root, storage);
        while let Some((ty, storage, id)) = graph.pending.pop() {
            graph.nodes[id] =
                graph.formula(signatures, facts, &mut self.source_enums, ty, storage)?;
        }
        let values = fixed_point::least_fixed_point(&graph.nodes);
        self.possibilities.extend(
            graph
                .ids
                .into_iter()
                .map(|(key, id)| (key, Possibility::from_bound(values[id]))),
        );
        Ok(Possibility::from_bound(values[root]))
    }
}

// The middle lattice value here means the match analysis did not classify the
// type. A language-level Unknown is already a possible value at the leaves.
impl Possibility {
    fn from_bound(value: Inhabitance) -> Self {
        match value {
            Inhabitance::Uninhabited => Self::Impossible,
            Inhabitance::Unknown => Self::Unclassified,
            Inhabitance::Inhabited => Self::Possible,
        }
    }

    fn bound(self) -> Inhabitance {
        match self {
            Self::Impossible => Inhabitance::Uninhabited,
            Self::Unclassified => Inhabitance::Unknown,
            Self::Possible => Inhabitance::Inhabited,
        }
    }
}

// This graph specializes at most one generic declaration on a path. Its cache
// is kept separate from summaries, which are valid only at an open root.
struct PayloadGraph<'a> {
    known: &'a HashMap<(TypeId, StorageDepth), Possibility>,
    ids: HashMap<(TypeId, StorageDepth), NodeId>,
    pending: Vec<(TypeId, StorageDepth, NodeId)>,
    nodes: Vec<NodeFormula>,
}

impl<'a> PayloadGraph<'a> {
    fn new(known: &'a HashMap<(TypeId, StorageDepth), Possibility>) -> Self {
        Self {
            known,
            ids: HashMap::new(),
            pending: Vec::new(),
            nodes: Vec::new(),
        }
    }

    fn push(&mut self, formula: NodeFormula) -> NodeId {
        let id = self.nodes.len();
        self.nodes.push(formula);
        id
    }

    fn node(&mut self, ty: TypeId, storage: StorageDepth) -> NodeId {
        let key = (ty, storage);
        if let Some(&id) = self.ids.get(&key) {
            return id;
        }
        let cached = self.known.get(&key).copied();
        let id = self.push(NodeFormula::Constant(
            cached.unwrap_or(Possibility::Unclassified).bound(),
        ));
        self.ids.insert(key, id);
        if cached.is_none() {
            self.pending.push((ty, storage, id));
        }
        id
    }

    fn formula(
        &mut self,
        signatures: &mut DeclarationSignatures,
        facts: &InhabitanceFacts,
        enums: &mut SourceEnumDomains,
        ty: TypeId,
        storage: StorageDepth,
    ) -> Result<NodeFormula, InhabitanceError> {
        let kind = signatures.types().kind(ty)?;
        if let Some(fact) = MatchDomains::shallow_possibility(signatures, facts, kind) {
            return Ok(NodeFormula::Constant(fact.bound()));
        }
        let mut terms = |parts: &[TypeId]| parts.iter().map(|&p| self.node(p, storage)).collect();
        let shape = match kind {
            TypeKind::Tuple(parts) => NodeFormula::Product(terms(parts)),
            TypeKind::ErrorUnion(parts) => NodeFormula::Sum(terms(parts)),
            TypeKind::Reference { referent, .. } => {
                NodeFormula::Product(terms(std::slice::from_ref(referent)))
            }
            TypeKind::Nominal {
                head: NominalHead::Intrinsic(head),
                substitution,
            } => {
                let args = signatures.types().substitution(*substitution)?;
                match head.inhabitance(args) {
                    IntrinsicInhabitance::Inhabited => {
                        NodeFormula::Constant(Inhabitance::Inhabited)
                    }
                    IntrinsicInhabitance::Payload(ty) => NodeFormula::Product(terms(&[ty])),
                    IntrinsicInhabitance::Either(parts) => NodeFormula::Sum(terms(&parts)),
                }
            }
            TypeKind::Nominal {
                head: NominalHead::Declaration(owner),
                substitution,
            } => {
                let owner = owner.clone();
                let substitution = *substitution;
                let args = signatures.types().substitution(substitution)?;
                if !args.is_empty() && storage != StorageDepth::Open {
                    // A known-live constructor needs no recursive specialization.
                    // No such witness is not proof of emptiness at a generic cut.
                    if storage == StorageDepth::GenericEnum
                        && enums.has_possible_variant(signatures, ty)?
                    {
                        return Ok(NodeFormula::Constant(Inhabitance::Inhabited));
                    }
                    // A flat enum in a struct field cannot re-enter the generic
                    // struct. Its existing constructor inventory needs no new type IDs.
                    if storage == StorageDepth::GenericStruct
                        && let Some(domain) = enums.get(signatures, ty)?
                    {
                        return Ok(NodeFormula::Constant(if domain.possible() == 0 {
                            Inhabitance::Uninhabited
                        } else {
                            Inhabitance::Inhabited
                        }));
                    }
                    return Ok(NodeFormula::Constant(Inhabitance::Unknown));
                }
                let next = |opened| if args.is_empty() { storage } else { opened };
                match signatures.declaration(&owner) {
                    FactState::Known(DeclarationSignature::Struct {
                        generic_parameters,
                        storage_fields,
                        ..
                    }) => {
                        let replacements =
                            parameter_replacements(&owner, generic_parameters, args)?;
                        let fields = storage_fields
                            .iter()
                            .map(|f| field_type(signatures, f))
                            .collect::<Result<Vec<_>, _>>()?;
                        self.product(
                            signatures,
                            fields,
                            &replacements,
                            next(StorageDepth::GenericStruct),
                        )?
                    }
                    FactState::Known(DeclarationSignature::Enum {
                        generic_parameters,
                        variants,
                    }) => {
                        let replacements =
                            parameter_replacements(&owner, generic_parameters, args)?;
                        let next = next(StorageDepth::GenericEnum);
                        let mut alternatives = Vec::with_capacity(variants.len());
                        for variant in variants.clone() {
                            let product = match variant_members(signatures, &variant)? {
                                Some(members) => self.product(
                                    signatures,
                                    members.into_iter().map(Some),
                                    &replacements,
                                    next,
                                )?,
                                None => NodeFormula::Constant(Inhabitance::Unknown),
                            };
                            alternatives.push(self.push(product));
                        }
                        NodeFormula::Sum(alternatives.into())
                    }
                    _ => NodeFormula::Constant(Inhabitance::Unknown),
                }
            }
            _ => NodeFormula::Constant(Inhabitance::Unknown),
        };
        Ok(shape)
    }

    fn product(
        &mut self,
        signatures: &mut DeclarationSignatures,
        fields: impl IntoIterator<Item = Option<TypeId>>,
        replacements: &BTreeMap<GenericParameterId, TypeId>,
        storage: StorageDepth,
    ) -> Result<NodeFormula, InhabitanceError> {
        let fields = fields
            .into_iter()
            .map(|field| {
                Ok(match field {
                    None => self.push(NodeFormula::Constant(Inhabitance::Unknown)),
                    Some(ty) => {
                        let ty = if replacements.is_empty() {
                            ty
                        } else {
                            signatures.types_mut().substitute(ty, replacements)?
                        };
                        self.node(ty, storage)
                    }
                })
            })
            .collect::<Result<Box<[_]>, InhabitanceError>>()?;
        Ok(NodeFormula::Product(fields))
    }
}
