use super::*;
use crate::{CanonicalTypeStore, TypeStoreError};

#[derive(Clone, Copy, Default, Eq, PartialEq)]
pub(super) enum BranchResults {
    #[default]
    Empty,
    Common(TypeId),
    Failed {
        prefix: TypeId,
    },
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

#[derive(Default)]
pub(super) struct MatchResults {
    certain: BranchResults,
    alternative: AlternativePrefix,
    pub(super) failure_undecided: bool,
}

#[derive(Clone, Copy, Default)]
enum AlternativePrefix {
    #[default]
    None,
    One(BranchResults),
    Several,
}

impl AlternativePrefix {
    fn record(&mut self, candidate: BranchResults, certain: BranchResults) {
        if candidate != certain {
            match self {
                Self::None => *self = Self::One(candidate),
                Self::One(previous) if *previous != candidate => *self = Self::Several,
                _ => {}
            }
        }
    }
}

impl MatchResults {
    pub(super) fn prefix(&self) -> Option<TypeId> {
        self.certain.prefix()
    }

    pub(super) fn has_alternative(&self) -> bool {
        !matches!(self.alternative, AlternativePrefix::None)
    }

    pub(super) fn disputed_context(&self, outer: Option<TypeId>) -> bool {
        match self.alternative {
            AlternativePrefix::None => false,
            AlternativePrefix::One(other) => other.prefix().or(outer) != self.prefix().or(outer),
            AlternativePrefix::Several => true,
        }
    }

    pub(super) fn defer_contextual_value(&mut self) {
        self.failure_undecided = true;
        self.alternative = AlternativePrefix::Several;
    }

    pub(super) fn include(
        &mut self,
        types: &CanonicalTypeStore,
        ty: TypeId,
        conditional: bool,
    ) -> Result<Option<IncompatibleBranches>, TypeStoreError> {
        let mut included = self.certain;
        let failure = included.include(types, ty)?;
        let selected = if conditional { None } else { failure };
        self.failure_undecided |= failure != selected;

        let alternate = match self.alternative {
            AlternativePrefix::None => None,
            AlternativePrefix::One(mut other) => {
                self.failure_undecided |= other.include(types, ty)? != selected;
                Some(other)
            }
            // Wider uncertainty is not a failure until another normal result needs a join.
            AlternativePrefix::Several => {
                self.failure_undecided = true;
                return Ok(None);
            }
        };

        if conditional {
            self.alternative.record(included, self.certain);
        } else {
            self.certain = included;
            self.alternative = AlternativePrefix::None;
        }
        if let Some(next) = alternate {
            self.alternative.record(next, self.certain);
        }
        Ok(selected.filter(|_| !self.failure_undecided))
    }
}

#[derive(Clone, Copy, Eq, PartialEq)]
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
