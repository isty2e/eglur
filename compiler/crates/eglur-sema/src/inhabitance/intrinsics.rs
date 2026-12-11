use super::{InhabitanceError, InhabitanceGraph, NodeFormula, NodeId};
use crate::{IntrinsicNominal, NominalHead, TypeId, TypeKind};

pub(super) enum IntrinsicInhabitance {
    Inhabited,
    Payload(TypeId),
    Either([TypeId; 2]),
}

impl IntrinsicNominal {
    pub(super) fn inhabitance(self, arguments: &[TypeId]) -> IntrinsicInhabitance {
        match self {
            Self::Opt => IntrinsicInhabitance::Inhabited,
            Self::Box | Self::Own => IntrinsicInhabitance::Payload(arguments[0]),
            Self::Res => IntrinsicInhabitance::Either([arguments[0], arguments[1]]),
        }
    }
}

enum Visit {
    Type(TypeId),
    Forward(TypeId),
    Sum(TypeId),
}

impl InhabitanceGraph<'_> {
    pub(super) fn build_intrinsic(&mut self, root: TypeId) -> Result<NodeId, InhabitanceError> {
        let mut visits = vec![Visit::Type(root)];
        let mut values = Vec::new();
        while let Some(visit) = visits.pop() {
            let (ty, node) = match visit {
                Visit::Type(ty) => {
                    if let Some(&node) = self.by_type.get(&ty) {
                        values.push(node);
                        continue;
                    }
                    let types = self.signatures.types();
                    let TypeKind::Nominal {
                        head: NominalHead::Intrinsic(head),
                        substitution,
                    } = types.kind(ty)?
                    else {
                        values.push(self.build_type(ty)?);
                        continue;
                    };
                    match head.inhabitance(types.substitution(*substitution)?) {
                        IntrinsicInhabitance::Inhabited => (ty, self.inhabited),
                        IntrinsicInhabitance::Payload(payload) => {
                            visits.extend([Visit::Forward(ty), Visit::Type(payload)]);
                            continue;
                        }
                        IntrinsicInhabitance::Either([left, right]) => {
                            visits.extend([Visit::Sum(ty), Visit::Type(right), Visit::Type(left)]);
                            continue;
                        }
                    }
                }
                Visit::Forward(ty) => (ty, values.pop().expect("visited payload")),
                Visit::Sum(ty) => {
                    let right = values.pop().expect("visited right alternative");
                    let left = values.pop().expect("visited left alternative");
                    (ty, self.add_node(NodeFormula::Sum(Box::new([left, right]))))
                }
            };
            // A child may re-enter an enclosing declaration. Publish only after it returns.
            self.by_type.insert(ty, node);
            values.push(node);
        }
        Ok(values.pop().expect("visited intrinsic root"))
    }
}
