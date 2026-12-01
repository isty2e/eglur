use super::*;

enum Leaf {
    Unchecked(TypeId),
    Possible,
    Impossible,
    Unclassified,
}

/// Rows are disjoint: Some(Some(value)), Some(None), and None, in that order.
pub(super) struct NestedOptionCoverage {
    roles: [CanonicalTarget; 2],
    leaf: Leaf,
    rows: [CoveredValues; 3],
    first_unreachable: Option<PatternId>,
    unresolved_overlap: bool,
}

impl NestedOptionCoverage {
    pub(super) fn new(roles: [CanonicalTarget; 2], leaf: TypeId) -> Self {
        Self {
            roles,
            leaf: Leaf::Unchecked(leaf),
            rows: Default::default(),
            first_unreachable: None,
            unresolved_overlap: false,
        }
    }

    pub(super) fn pending_leaf(&self) -> Option<TypeId> {
        match self.leaf {
            Leaf::Unchecked(ty) => Some(ty),
            _ => None,
        }
    }

    pub(super) fn leaf_checked(&self) -> bool {
        !matches!(self.leaf, Leaf::Unchecked(_))
    }

    pub(super) fn check_leaf(
        &mut self,
        impossible: Option<bool>,
        remaining: &mut [RemainingInputs; 3],
    ) {
        self.leaf = match impossible {
            Some(true) => {
                self.rows[0] = CoveredValues::Whole;
                remaining[0].state = Remainder::Empty;
                Leaf::Impossible
            }
            Some(false) => Leaf::Possible,
            None => Leaf::Unclassified,
        };
    }

    fn extents(&self, pattern: &PatternCheck) -> [Option<PatternExtent<LiteralHead>>; 3] {
        let extent = Some(pattern.extent);
        let [some, none] = &self.roles;
        match (&pattern.constructor, &pattern.nested) {
            (None, _) => [extent; 3],
            (Some(v), _) if v == none => [None, None, extent],
            (Some(v), None) if v == some => [extent, extent, None],
            (Some(v), Some((inner, extent))) if v == some && inner == some => {
                [Some(*extent), None, None]
            }
            (Some(v), Some((inner, extent))) if v == some && inner == none => {
                [None, Some(*extent), None]
            }
            (Some(v), _) if v == some => [
                Some(PatternExtent::Partial),
                Some(PatternExtent::Partial),
                None,
            ],
            _ => [Some(PatternExtent::Partial); 3],
        }
    }

    pub(super) fn observe(
        &mut self,
        arm: &eglur_hir::MatchArm,
        pattern: &PatternCheck,
    ) -> ([HeadMatch; 3], bool, bool) {
        if pattern.requires_never {
            self.first_unreachable.get_or_insert(arm.pattern);
            return ([HeadMatch::Miss; 3], true, false);
        }
        let extents = self.extents(pattern);
        let guarded = arm.guard.is_some();
        let mut shadowed = true;
        let mut known_entry = false;
        for (i, (row, extent)) in self.rows.iter_mut().zip(extents).enumerate() {
            if let Some(extent) = extent {
                let uncertain = row.overlap_unknown(extent)
                    || i == 0 && matches!(self.leaf, Leaf::Unclassified);
                if row.observe(extent, guarded) != HeadCoverage::AlreadyCovered {
                    shadowed = false;
                    known_entry |= !uncertain;
                }
            }
        }
        let overlap = !shadowed && !known_entry;
        self.unresolved_overlap |= overlap;
        if shadowed {
            self.first_unreachable.get_or_insert(arm.pattern);
        }
        (
            extents.map(|extent| extent.map_or(HeadMatch::Miss, HeadMatch::from)),
            shadowed,
            overlap,
        )
    }

    pub(super) fn outer_heads(
        &self,
        [value, empty, none]: [HeadMatch; 3],
    ) -> Option<[HeadMatch; 2]> {
        // Guard fallthrough tracks ownership separately for the two outer constructors.
        (matches!(self.leaf, Leaf::Impossible) || value == empty).then_some([empty, none])
    }

    pub(super) fn finish(self) -> CheckedMatchPatterns {
        let coverage = if let Some(pattern) = self.first_unreachable {
            Coverage::Unreachable(pattern)
        } else if self.rows.iter().enumerate().any(|(i, row)| {
            (i != 0 || !matches!(self.leaf, Leaf::Unclassified))
                && !matches!(row, CoveredValues::Whole)
                && !row.may_cover_remainder()
        }) {
            Coverage::NonExhaustive
        } else if self
            .rows
            .iter()
            .all(|row| matches!(row, CoveredValues::Whole))
            && !self.unresolved_overlap
        {
            Coverage::Exhaustive
        } else {
            Coverage::Unknown
        };
        CheckedMatchPatterns {
            carriers: None,
            coverage,
        }
    }
}
