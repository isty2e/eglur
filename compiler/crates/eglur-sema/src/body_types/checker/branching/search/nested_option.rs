use super::*;

enum Leaf {
    Unchecked(TypeId),
    Checked(PayloadDomain),
}

impl Leaf {
    fn possibility(&self) -> Possibility {
        match self {
            Self::Unchecked(_) => Possibility::Unclassified,
            Self::Checked(domain) => domain.possibility(),
        }
    }

    fn extent(
        &self,
        pattern: &NestedConstructor<LiteralHead>,
        roles: &[CanonicalTarget; 2],
    ) -> Option<PatternExtent<LiteralHead>> {
        let Some((head, payload)) = &pattern.child else {
            return Some(pattern.extent);
        };
        let (selected, alternative) = match self {
            Self::Checked(PayloadDomain::Option { some }) if head == &roles[0] => {
                (*some, Possibility::Possible)
            }
            Self::Checked(PayloadDomain::Option { some }) if head == &roles[1] => {
                (Possibility::Possible, *some)
            }
            Self::Checked(PayloadDomain::Source(domain)) => {
                if domain.is_impossible(head) {
                    return None;
                }
                (
                    Possibility::Possible,
                    if domain.possible() > 1 {
                        Possibility::Possible
                    } else {
                        Possibility::Impossible
                    },
                )
            }
            _ => return Some(pattern.extent),
        };
        match (selected, alternative, payload) {
            (Possibility::Impossible, _, _) => None,
            (Possibility::Possible, Possibility::Possible, PayloadTest::All)
            | (Possibility::Possible, _, PayloadTest::Literal) => {
                Some(PatternExtent::WithKnownMiss)
            }
            (Possibility::Possible, Possibility::Impossible, PayloadTest::All) => {
                Some(PatternExtent::All)
            }
            _ => Some(pattern.extent),
        }
    }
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

    pub(super) fn pending_leaf(
        &self,
        pattern: &PatternCheck,
        refine_guard: bool,
    ) -> Option<TypeId> {
        let Leaf::Unchecked(ty) = self.leaf else {
            return None;
        };
        if matches!(self.rows[0], CoveredValues::Whole) {
            return None;
        }
        let [value, empty, none] = self.extents(pattern);
        // A split guard can use optional leaf evidence to refine ownership fallthrough.
        if refine_guard && pattern.nested.is_some() {
            return Some(ty);
        }
        let other_witness = [empty, none]
            .into_iter()
            .zip(&self.rows[1..])
            .any(|(extent, row)| {
                extent.is_some_and(|e| {
                    !matches!(row, CoveredValues::Whole) && !row.overlap_unknown(e)
                })
            });
        (value.is_some() && !other_witness).then_some(ty)
    }

    pub(super) fn pending_final_leaf(&self) -> Option<TypeId> {
        let Leaf::Unchecked(ty) = self.leaf else {
            return None;
        };
        (self.first_unreachable.is_none()
            && !matches!(self.rows[0], CoveredValues::Whole)
            && self.rows[1..]
                .iter()
                .all(|row| matches!(row, CoveredValues::Whole) || row.may_cover_remainder()))
        .then_some(ty)
    }

    pub(super) fn leaf_checked(&self) -> bool {
        !matches!(self.leaf, Leaf::Unchecked(_))
    }

    pub(super) fn check_leaf(
        &mut self,
        domain: PayloadDomain,
        remaining: &mut [RemainingInputs; 3],
    ) {
        if domain.possibility() == Possibility::Impossible {
            self.rows[0] = CoveredValues::Whole;
            remaining[0].state = Remainder::Empty;
        }
        self.leaf = Leaf::Checked(domain);
    }

    fn extents(&self, pattern: &PatternCheck) -> [Option<PatternExtent<LiteralHead>>; 3] {
        let extent = Some(pattern.extent);
        let [some, none] = &self.roles;
        match (&pattern.constructor, &pattern.nested) {
            (None, _) => [extent; 3],
            (Some(v), _) if v == none => [None, None, extent],
            (Some(v), None) if v == some => [extent, extent, None],
            (Some(v), Some(inner)) if v == some && &inner.head == some => {
                [self.leaf.extent(inner, &self.roles), None, None]
            }
            (Some(v), Some(inner)) if v == some && &inner.head == none => {
                [None, Some(inner.extent), None]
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
                    || i == 0 && self.leaf.possibility() == Possibility::Unclassified;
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
        (self.leaf.possibility() == Possibility::Impossible || value == empty)
            .then_some([empty, none])
    }

    pub(super) fn finish(self) -> CheckedMatchPatterns {
        let coverage = if let Some(pattern) = self.first_unreachable {
            Coverage::Unreachable(pattern)
        } else if self.rows.iter().enumerate().any(|(i, row)| {
            (i != 0 || self.leaf.possibility() == Possibility::Possible)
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
            Coverage::Unknown(TypecheckCapability::AnalyzePatternCoverage)
        };
        CheckedMatchPatterns {
            carriers: None,
            coverage,
        }
    }
}
