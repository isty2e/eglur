use super::*;
use crate::{CanonicalTypeStore, TypeStoreError};

pub(super) enum BranchResults {
    Empty,
    Common(TypeId),
    Failed { prefix: TypeId },
}

impl BranchResults {
    pub(super) fn prefix(&self) -> Option<TypeId> {
        match *self {
            Self::Empty => None,
            Self::Common(ty) | Self::Failed { prefix: ty } => Some(ty),
        }
    }

    pub(super) fn include(
        &mut self,
        types: &CanonicalTypeStore,
        right: TypeId,
    ) -> Result<Option<IncompatibleBranches>, TypeStoreError> {
        let left = match *self {
            Self::Empty => {
                *self = Self::Common(right);
                return Ok(None);
            }
            Self::Common(left) => left,
            Self::Failed { .. } => return Ok(None),
        };
        if left == right {
            return Ok(None);
        }
        if !matches!(types.kind(left)?, TypeKind::RawPointer { .. })
            && !matches!(types.kind(right)?, TypeKind::RawPointer { .. })
        {
            if types.is_assignable(right, left)? {
                return Ok(None);
            }
            if types.is_assignable(left, right)? {
                *self = Self::Common(right);
                return Ok(None);
            }
        }

        // Later branches still use the successful prefix for contextual typing.
        *self = Self::Failed { prefix: left };
        Ok(Some(IncompatibleBranches { left, right }))
    }
}

pub(super) struct IncompatibleBranches {
    left: TypeId,
    right: TypeId,
}

impl IncompatibleBranches {
    pub(super) fn data(
        self,
        checker: &BodyChecker<'_, '_, '_>,
    ) -> Result<BTreeMap<Box<str>, DiagnosticDataValue>, BodyFlow> {
        Ok(BTreeMap::from([
            ("left_type".into(), checker.format_type(self.left)?.into()),
            ("right_type".into(), checker.format_type(self.right)?.into()),
        ]))
    }
}
