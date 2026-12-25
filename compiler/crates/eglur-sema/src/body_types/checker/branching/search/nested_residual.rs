use super::*;

enum Leaf {
    EmptyPayload,
    Unchecked(TypeId, Possibility),
    Checked(PayloadDomain),
}

impl Leaf {
    fn possibility(&self) -> Possibility {
        match self {
            Self::EmptyPayload => Possibility::Possible,
            Self::Unchecked(_, p) => *p,
            Self::Checked(domain) => domain.possibility(),
        }
    }

    fn extent(
        &self,
        pattern: &NestedConstructor<LiteralHead>,
        option_roles: Option<&[CanonicalTarget; 2]>,
    ) -> Option<PatternExtent<LiteralHead>> {
        let Some((head, payload)) = &pattern.child else {
            return Some(pattern.extent);
        };
        let (selected, alternative) = match self {
            Self::Checked(PayloadDomain::Option { some })
                if option_roles.is_some_and(|rs| head == &rs[0]) =>
            {
                (*some, Possibility::Possible)
            }
            Self::Checked(PayloadDomain::Option { some })
                if option_roles.is_some_and(|rs| head == &rs[1]) =>
            {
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

pub(in crate::body_types::checker) enum ResidualBranch {
    Single(Option<(TypeId, Possibility)>),
    Split([CanonicalTarget; 2], [Option<(TypeId, Possibility)>; 2]),
}

struct Row {
    outer: usize,
    inner: Option<CanonicalTarget>,
    leaf: Leaf,
    covered: CoveredValues,
}

pub(super) struct NestedResidualCoverage {
    outer: [CanonicalTarget; 2],
    option_roles: Option<[CanonicalTarget; 2]>,
    rows: Box<[Row]>,
    analyzed: bool,
    pub(super) first_unreachable: Option<PatternId>,
    unclassified_entry: bool,
}

impl NestedResidualCoverage {
    pub(super) fn new(
        outer: [CanonicalTarget; 2],
        branches: [ResidualBranch; 2],
        option_roles: Option<[CanonicalTarget; 2]>,
    ) -> Self {
        let mut rows = Vec::with_capacity(MAX_RESIDUAL_PATHS);
        for (outer, branch) in branches.into_iter().enumerate() {
            let mut push = |inner, payload: Option<(TypeId, Possibility)>| {
                let leaf = payload.map_or(Leaf::EmptyPayload, |(ty, p)| Leaf::Unchecked(ty, p));
                rows.push(Row {
                    outer,
                    inner,
                    leaf,
                    covered: CoveredValues::default(),
                });
            };
            match branch {
                ResidualBranch::Single(payload) => push(None, payload),
                ResidualBranch::Split(roles, payloads) => {
                    for (role, ty) in roles.into_iter().zip(payloads) {
                        push(Some(role), ty);
                    }
                }
            }
        }
        Self {
            outer,
            option_roles,
            rows: rows.into_boxed_slice(),
            analyzed: false,
            first_unreachable: None,
            unclassified_entry: false,
        }
    }

    pub(super) fn empty_rows(&self) -> [bool; MAX_RESIDUAL_PATHS] {
        std::array::from_fn(|i| i >= self.rows.len())
    }

    pub(super) fn head_count(&self) -> usize {
        (0..2)
            .filter(|&i| self.rows.iter().any(|row| row.outer == i))
            .count()
    }

    fn extent(&self, row: &Row, pattern: &PatternCheck) -> Option<PatternExtent<LiteralHead>> {
        if let Some(head) = &pattern.constructor {
            if head != &self.outer[row.outer] {
                return None;
            }
            if let (Some(role), Some(inner)) = (&row.inner, &pattern.nested) {
                return if role == &inner.head {
                    row.leaf.extent(inner, self.option_roles.as_ref())
                } else {
                    None
                };
            }
        }
        Some(pattern.extent)
    }

    pub(super) fn pending_leaf(
        &self,
        pattern: &PatternCheck,
        refine_guard: bool,
        remaining: &[RemainingInputs; MAX_RESIDUAL_PATHS],
    ) -> Option<TypeId> {
        let mut needed = None;
        let mut normal_needed = None;
        let mut known_entry = false;
        let mut normal_entry = false;
        for (row, rest) in self.rows.iter().zip(remaining) {
            if matches!(row.covered, CoveredValues::Whole) {
                continue;
            }
            let extent = self.extent(row, pattern);
            let normal = extent.is_some_and(|e| rest.intersect(e.into()) != HeadMatch::Miss);
            if let Leaf::Unchecked(ty, p) = row.leaf {
                let examines_child = extent.is_some()
                    && row.inner.is_some()
                    && pattern.nested.as_ref().is_some_and(|n| n.child.is_some());
                let guard_sibling = refine_guard
                    && p == Possibility::Unclassified
                    && pattern.nested.is_some()
                    && pattern.constructor.as_ref() == Some(&self.outer[row.outer]);
                if examines_child || guard_sibling {
                    return Some(ty);
                }
                if extent.is_some() && p == Possibility::Unclassified {
                    needed = Some(ty);
                    if normal {
                        normal_needed = Some(ty);
                    }
                }
            }
            if extent
                .is_some_and(|e| row.entry(e, Possibility::Unclassified) == Possibility::Possible)
            {
                known_entry = true;
                normal_entry |= normal && rest.state == Remainder::Open;
            }
        }
        if !known_entry {
            needed
        } else if !normal_entry {
            normal_needed
        } else {
            None
        }
    }

    pub(super) fn pending_final_leaf(&self) -> Option<TypeId> {
        if self.first_unreachable.is_some()
            || self
                .rows
                .iter()
                .any(|row| row.gap() == Possibility::Possible)
        {
            return None;
        }
        self.rows.iter().find_map(|r| match r.leaf {
            Leaf::Unchecked(ty, Possibility::Unclassified)
                if !matches!(r.covered, CoveredValues::Whole) =>
            {
                Some(ty)
            }
            _ => None,
        })
    }

    pub(super) fn uses_inhabitance(&self) -> bool {
        self.analyzed
    }

    pub(super) fn needs_witness(&self, pattern: &PatternCheck) -> bool {
        !pattern.requires_never
            && self.rows.iter().any(|r| {
                !matches!(r.covered, CoveredValues::Whole)
                    && matches!(
                        self.extent(r, pattern),
                        Some(PatternExtent::Partial | PatternExtent::WithKnownMiss)
                    )
            })
    }

    pub(super) fn check_leaf(
        &mut self,
        ty: TypeId,
        domain: PayloadDomain,
        remaining: &mut [RemainingInputs; MAX_RESIDUAL_PATHS],
    ) {
        for (row, rest) in self.rows.iter_mut().zip(remaining) {
            if matches!(row.leaf, Leaf::Unchecked(id, _) if id == ty) {
                if domain.possibility() == Possibility::Impossible {
                    row.covered = CoveredValues::Whole;
                    rest.state = Remainder::Empty;
                }
                row.leaf = Leaf::Checked(domain.clone());
            }
        }
        self.analyzed = true;
    }

    pub(super) fn observe(
        &mut self,
        arm: &eglur_hir::MatchArm,
        pattern: &PatternCheck,
        remaining: &[RemainingInputs; MAX_RESIDUAL_PATHS],
        (witness, analyzed): (Possibility, bool),
        duplicate: bool,
        normal_stopped: bool,
    ) -> ([HeadMatch; MAX_RESIDUAL_PATHS], Possibility, Possibility) {
        self.analyzed |= analyzed;
        if duplicate || pattern.requires_never || witness == Possibility::Impossible {
            self.exclude_arm(arm.pattern);
            return (
                [HeadMatch::Miss; MAX_RESIDUAL_PATHS],
                Possibility::Impossible,
                Possibility::Impossible,
            );
        }
        let extents: [_; MAX_RESIDUAL_PATHS] =
            std::array::from_fn(|i| self.rows.get(i).and_then(|r| self.extent(r, pattern)));
        let mut entry = Possibility::Impossible;
        let mut normal = Possibility::Impossible;
        for ((row, extent), rest) in self.rows.iter_mut().zip(extents).zip(remaining) {
            if let Some(extent) = extent {
                let witness = row.entry(extent, witness);
                if row.covered.observe(extent, arm.guard.is_some()) != HeadCoverage::AlreadyCovered
                {
                    entry = entry.max(witness);
                    if !normal_stopped && rest.intersect(extent.into()) != HeadMatch::Miss {
                        normal = normal.max(if rest.state == Remainder::Uncertain {
                            witness.min(Possibility::Unclassified)
                        } else {
                            witness
                        });
                    }
                }
            }
        }
        self.unclassified_entry |=
            entry == Possibility::Unclassified || normal == Possibility::Unclassified;
        if entry == Possibility::Impossible {
            self.exclude_arm(arm.pattern);
        }
        (
            extents.map(|e| e.map_or(HeadMatch::Miss, HeadMatch::from)),
            entry,
            normal,
        )
    }

    pub(super) fn outer_heads(
        &self,
        heads: [HeadMatch; MAX_RESIDUAL_PATHS],
    ) -> Option<[HeadMatch; 2]> {
        let mut outer = [None; 2];
        for (row, head) in self.rows.iter().zip(heads) {
            if row.leaf.possibility() != Possibility::Impossible
                && outer[row.outer]
                    .replace(head)
                    .is_some_and(|other| other != head)
            {
                return None;
            }
        }
        Some(outer.map(|head| head.unwrap_or(HeadMatch::Miss)))
    }

    pub(super) fn exclude_arm(&mut self, pattern: PatternId) {
        self.first_unreachable.get_or_insert(pattern);
    }

    pub(super) fn finish(self) -> CheckedMatchPatterns {
        let coverage = if let Some(pattern) = self.first_unreachable {
            Coverage::Unreachable(pattern)
        } else if self.rows.iter().any(|r| r.gap() == Possibility::Possible) {
            Coverage::NonExhaustive
        } else if self
            .rows
            .iter()
            .all(|r| matches!(r.covered, CoveredValues::Whole))
            && !self.unclassified_entry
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

impl Row {
    fn entry(&self, extent: PatternExtent<LiteralHead>, witness: Possibility) -> Possibility {
        // A counterexample proves that the pattern misses a value, not that it matches one.
        let possible = if matches!(
            extent,
            PatternExtent::Partial | PatternExtent::WithKnownMiss
        ) {
            witness
        } else {
            Possibility::Possible
        };
        self.leaf.possibility().min(possible)
    }

    fn gap(&self) -> Possibility {
        self.leaf.possibility().min(self.covered.remainder())
    }
}
