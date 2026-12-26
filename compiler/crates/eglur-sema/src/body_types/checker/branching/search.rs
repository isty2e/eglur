use super::*;

mod nested_residual;
mod partition;
mod tuple_fields;
use nested_residual::NestedResidualCoverage;
pub(in super::super) use nested_residual::ResidualBranch;
pub(super) use partition::MatchPartition;
use tuple_fields::TupleColumns;
pub(super) use tuple_fields::TupleRefinement;

// Two outer constructors, each with at most two inner constructors.
const MAX_RESIDUAL_PATHS: usize = 4;

pub(in super::super) enum Coverage {
    Exhaustive,
    Unreachable(PatternId),
    NonExhaustive,
    Unknown(TypecheckCapability),
}

pub(super) struct CheckedMatchPatterns {
    pub(super) carriers: Option<Vec<CarrierArm>>,
    pub(super) coverage: Coverage,
}

#[derive(Clone, Copy, Eq, PartialEq)]
enum HeadCoverage {
    AlreadyCovered,
    Whole,
    Partial,
    Opaque,
}

#[derive(Clone, Default)]
struct LiteralValues {
    bools: u8,
    integers: BTreeMap<PrimitiveType, BTreeSet<i128>>,
    open: BTreeSet<OpenLiteral>,
}

impl LiteralValues {
    fn is_empty(&self) -> bool {
        self.bools == 0 && self.integers.is_empty() && self.open.is_empty()
    }

    fn contains(&self, value: PatternValue) -> bool {
        match value {
            PatternValue::Bool(b) => self.bools & (1 << u8::from(b)) != 0,
            PatternValue::Integer(n) => self
                .integers
                .get(&n.primitive())
                .is_some_and(|vs| vs.contains(&n.value())),
            PatternValue::Open(value) => self.open.contains(&value),
        }
    }

    fn insert(&mut self, literal: LiteralHead) -> HeadCoverage {
        let (added, full) = match literal.value {
            PatternValue::Bool(b) => {
                let bit = 1 << u8::from(b);
                let added = self.bools & bit == 0;
                self.bools |= bit;
                (added, self.bools == 0b11)
            }
            PatternValue::Integer(n) => {
                let values = self.integers.entry(n.primitive()).or_default();
                let added = values.insert(n.value());
                let (min, max) = n.primitive().integer_bounds().expect("validated integer");
                (added, values.len() as i128 == max - min + 1)
            }
            PatternValue::Open(value) => (self.open.insert(value), false),
        };
        if !added {
            HeadCoverage::AlreadyCovered
        } else if literal.exact_domain && full {
            HeadCoverage::Whole
        } else {
            HeadCoverage::Partial
        }
    }
}

#[derive(Clone, Copy, Eq, PartialEq)]
enum StructuralRows {
    None,
    // One structural pattern has a known counterexample in this row.
    OneWithMiss,
    Unknown,
}

#[derive(Clone)]
enum CoveredValues {
    Open {
        literals: LiteralValues,
        structural: StructuralRows,
    },
    Whole,
}

impl Default for CoveredValues {
    fn default() -> Self {
        Self::Open {
            literals: LiteralValues::default(),
            structural: StructuralRows::None,
        }
    }
}

impl CoveredValues {
    fn covers(&self, extent: PatternExtent<LiteralHead>) -> bool {
        match self {
            Self::Whole => true,
            Self::Open { literals, .. } => {
                matches!(extent, PatternExtent::Literal(lit) if literals.contains(lit.value))
            }
        }
    }

    fn observe(&mut self, extent: PatternExtent<LiteralHead>, guarded: bool) -> HeadCoverage {
        if guarded {
            return if self.covers(extent) {
                HeadCoverage::AlreadyCovered
            } else {
                HeadCoverage::Partial
            };
        }
        let Self::Open {
            literals: values,
            structural,
        } = self
        else {
            return HeadCoverage::AlreadyCovered;
        };
        let head = match extent {
            PatternExtent::Literal(literal) => {
                let head = values.insert(literal);
                if head == HeadCoverage::Partial && *structural == StructuralRows::OneWithMiss {
                    *structural = StructuralRows::Unknown;
                }
                head
            }
            PatternExtent::All => HeadCoverage::Whole,
            PatternExtent::WithKnownMiss | PatternExtent::Partial => {
                *structural = if matches!(extent, PatternExtent::WithKnownMiss)
                    && *structural == StructuralRows::None
                    && values.is_empty()
                {
                    StructuralRows::OneWithMiss
                } else {
                    StructuralRows::Unknown
                };
                HeadCoverage::Opaque
            }
        };
        if head == HeadCoverage::Whole {
            *self = Self::Whole;
        }
        head
    }

    fn may_cover_remainder(&self) -> bool {
        matches!(
            self,
            Self::Open {
                structural: StructuralRows::Unknown,
                ..
            }
        )
    }

    fn remainder(&self) -> Possibility {
        match self {
            Self::Whole => Possibility::Impossible,
            row if row.may_cover_remainder() => Possibility::Unclassified,
            _ => Possibility::Possible,
        }
    }

    fn has_structural_rows(&self) -> bool {
        matches!(self, Self::Open { structural, .. } if *structural != StructuralRows::None)
    }

    fn overlap_unknown(&self, extent: PatternExtent<LiteralHead>) -> bool {
        let Self::Open {
            literals,
            structural,
        } = self
        else {
            return false;
        };
        match structural {
            StructuralRows::Unknown => true,
            StructuralRows::OneWithMiss => !matches!(extent, PatternExtent::All),
            StructuralRows::None => {
                !literals.is_empty()
                    && matches!(
                        extent,
                        PatternExtent::Partial | PatternExtent::WithKnownMiss
                    )
            }
        }
    }
}

struct CoveragePrefix {
    bare: CoveredValues,
    variants: BTreeMap<CanonicalTarget, CoveredValues>,
    whole_source_variants: usize,
    opaque_source_variants: usize,
    unclassified_entry: bool,
    total: bool,
    known_scalar_remainder: bool,
    first_unreachable: Option<PatternId>,
    carriers: Option<Vec<CarrierArm>>,
}

impl CoveragePrefix {
    fn new(domain: &MatchDomain) -> Self {
        let mut variants = BTreeMap::new();
        if let Some(roles) = domain.roles() {
            for (role, impossible) in roles.iter().zip(domain.impossible_roles()) {
                if impossible {
                    variants.insert(role.clone(), CoveredValues::Whole);
                }
            }
        }
        Self {
            bare: CoveredValues::default(),
            variants,
            whole_source_variants: 0,
            opaque_source_variants: 0,
            unclassified_entry: false,
            total: matches!(domain, MatchDomain::Source(en) if en.possible() == 0)
                || domain.roles().is_some() && domain.impossible_roles() == [true, true],
            known_scalar_remainder: matches!(domain, MatchDomain::Literal),
            first_unreachable: None,
            carriers: matches!(
                domain,
                MatchDomain::Intrinsic {
                    carrier: true,
                    roles: Some(_),
                    ..
                }
            )
            .then(Vec::new),
        }
    }

    fn covers_variant(&self, variant: &CanonicalTarget) -> bool {
        matches!(self.variants.get(variant), Some(CoveredValues::Whole))
    }

    fn has_source_gap(&self, en: &SourceEnumDomain) -> bool {
        !self.bare.has_structural_rows()
            && self.whole_source_variants + self.opaque_source_variants < en.possible()
    }

    fn observe(
        &mut self,
        domain: &MatchDomain,
        arm: &eglur_hir::MatchArm,
        pattern: PatternCheck,
        duplicate: bool,
    ) -> bool {
        let roles = domain.roles();
        if let (Some(roles), Some(facts)) = (roles, &mut self.carriers) {
            let present_covered =
                matches!(self.variants.get(&roles[0]), Some(CoveredValues::Whole));
            if let Some(fact) = pattern.carrier_arm(roles.each_ref(), present_covered) {
                facts.push(fact);
            } else {
                self.carriers = None;
            }
        }

        let shadowed = duplicate
            || self.observe_test(
                domain,
                pattern.constructor,
                pattern.extent,
                arm.guard.is_some(),
            );
        if shadowed {
            self.first_unreachable.get_or_insert(arm.pattern);
        }
        shadowed
    }

    fn observe_test(
        &mut self,
        domain: &MatchDomain,
        constructor: Option<CanonicalTarget>,
        extent: PatternExtent<LiteralHead>,
        guarded: bool,
    ) -> bool {
        if let MatchDomain::Source(en) = domain
            && constructor.as_ref().is_some_and(|v| en.is_impossible(v))
        {
            return true;
        }
        let roles = domain.roles();
        let bare = constructor.is_none();
        let values = match constructor {
            Some(variant) => self.variants.entry(variant).or_default(),
            None => &mut self.bare,
        };
        let was_uncertain = values.may_cover_remainder();
        let head = values.observe(extent, guarded);
        let now_uncertain = values.may_cover_remainder();
        if !bare && matches!(domain, MatchDomain::Source(_)) && was_uncertain != now_uncertain {
            if now_uncertain {
                self.opaque_source_variants += 1;
            } else {
                self.opaque_source_variants -= 1;
            }
        }
        let shadowed = self.total || head == HeadCoverage::AlreadyCovered;
        match head {
            HeadCoverage::Whole => {
                self.total |= if bare {
                    true
                } else if let MatchDomain::Source(en) = domain {
                    self.whole_source_variants += 1;
                    self.whole_source_variants == en.possible()
                } else {
                    roles.is_some_and(|rs| rs.iter().all(|v| self.covers_variant(v)))
                };
            }
            HeadCoverage::Opaque => self.known_scalar_remainder = false,
            HeadCoverage::AlreadyCovered | HeadCoverage::Partial => {}
        }
        shadowed
    }

    fn finish(self, domain: &MatchDomain) -> CheckedMatchPatterns {
        let coverage = if let Some(rows) = domain.residual_refinement() {
            let gap = if self.total {
                Possibility::Impossible
            } else {
                rows.witness(|i| self.variant_remainder(&rows.roles[i]))
            };
            match (self.first_unreachable, gap) {
                (Some(pattern), _) => Coverage::Unreachable(pattern),
                (None, Possibility::Possible) => Coverage::NonExhaustive,
                (None, Possibility::Impossible) if !self.unclassified_entry => Coverage::Exhaustive,
                _ => Coverage::Unknown(rows.missing),
            }
        } else if let Some(pattern) = self.first_unreachable {
            Coverage::Unreachable(pattern)
        } else if self.total {
            Coverage::Exhaustive
        } else if let MatchDomain::Source(en) = domain {
            // An opaque row may cover its own remaining values, but not another variant's.
            if self.has_source_gap(en) {
                Coverage::NonExhaustive
            } else {
                Coverage::Unknown(TypecheckCapability::AnalyzePatternCoverage)
            }
        } else if self.known_scalar_remainder
            || domain.roles().is_some_and(|rs| {
                rs.iter()
                    .any(|r| self.variant_remainder(r) == Possibility::Possible)
            })
        {
            Coverage::NonExhaustive
        } else {
            Coverage::Unknown(TypecheckCapability::AnalyzePatternCoverage)
        };
        CheckedMatchPatterns {
            carriers: self.carriers,
            coverage,
        }
    }

    fn variant_remainder(&self, role: &CanonicalTarget) -> Possibility {
        self.variants
            .get(role)
            .map_or(Possibility::Possible, CoveredValues::remainder)
    }
}

struct ResidualRows<'a> {
    roles: &'a [CanonicalTarget; 2],
    heads: &'a [Possibility; 2],
    missing: TypecheckCapability,
}

impl ResidualRows<'_> {
    /// A row needs both a possible constructor and a matching remaining value.
    fn witness(&self, row: impl Fn(usize) -> Possibility) -> Possibility {
        self.heads[0].min(row(0)).max(self.heads[1].min(row(1)))
    }
}

/// Coverage ignores guards. Ordered evaluation also removes matched inputs when a guard cannot return.
pub(in super::super) enum MatchDomain {
    Open,
    Literal,
    Source(std::rc::Rc<SourceEnumDomain>),
    Intrinsic {
        roles: Option<[CanonicalTarget; 2]>,
        heads: [Possibility; 2],
        analyzed: bool,
        carrier: bool,
    },
}

impl MatchDomain {
    pub(in super::super) fn covers_choices<'a>(
        &self,
        choices: impl Iterator<Item = (Option<&'a CanonicalTarget>, PatternExtent<LiteralHead>)>,
    ) -> bool {
        let mut rows = BTreeMap::<_, CoveredValues>::new();
        let mut complete = 0;
        for (head, extent) in choices {
            if let (Self::Source(en), Some(head)) = (self, head)
                && en.is_impossible(head)
            {
                continue;
            }
            if rows.entry(head).or_default().observe(extent, false) == HeadCoverage::Whole {
                if head.is_none() {
                    return true;
                }
                complete += 1;
            }
        }
        match self {
            Self::Source(en) => complete == en.possible(),
            Self::Intrinsic {
                roles: Some(roles),
                heads,
                ..
            } if !heads.contains(&Possibility::Unclassified) => {
                roles.iter().zip(heads).all(|(role, possible)| {
                    *possible == Possibility::Impossible
                        || matches!(rows.get(&Some(role)), Some(CoveredValues::Whole))
                })
            }
            _ => false,
        }
    }

    fn roles(&self) -> Option<&[CanonicalTarget; 2]> {
        match self {
            Self::Intrinsic { roles, .. } => roles.as_ref(),
            _ => None,
        }
    }

    fn impossible_roles(&self) -> [bool; 2] {
        match self {
            Self::Intrinsic { heads, .. } => heads.map(|p| p == Possibility::Impossible),
            _ => [false; 2],
        }
    }

    fn residual_refinement(&self) -> Option<ResidualRows<'_>> {
        match self {
            Self::Intrinsic {
                roles: Some(roles),
                heads,
                analyzed,
                carrier: false,
            } if *heads != [Possibility::Possible; 2] => Some(ResidualRows {
                roles,
                heads,
                missing: if *analyzed {
                    TypecheckCapability::AnalyzePatternCoverage
                } else {
                    TypecheckCapability::AnalyzeInhabitance
                },
            }),
            _ => None,
        }
    }

    pub(in super::super) fn uses_inhabitance(&self) -> bool {
        matches!(
            self,
            Self::Source(_) | Self::Intrinsic { analyzed: true, .. }
        )
    }
}

#[derive(Clone, Copy, Eq, PartialEq)]
enum HeadMatch {
    Miss,
    Opaque,
    Literal(LiteralHead),
    All,
}

impl From<PatternExtent<LiteralHead>> for HeadMatch {
    fn from(extent: PatternExtent<LiteralHead>) -> Self {
        match extent {
            PatternExtent::All => Self::All,
            PatternExtent::Literal(literal) => Self::Literal(literal),
            PatternExtent::WithKnownMiss | PatternExtent::Partial => Self::Opaque,
        }
    }
}

#[derive(Clone, Copy, Eq, PartialEq)]
enum Remainder {
    Empty,
    Open,
    Uncertain,
}

struct RemainingInputs {
    state: Remainder,
    excluded: LiteralValues,
}

impl RemainingInputs {
    fn new(empty: bool) -> Self {
        Self {
            state: if empty {
                Remainder::Empty
            } else {
                Remainder::Open
            },
            excluded: LiteralValues::default(),
        }
    }

    fn intersect(&self, head: HeadMatch) -> HeadMatch {
        if self.state == Remainder::Empty
            || matches!(head, HeadMatch::Literal(literal) if self.excluded.contains(literal.value))
        {
            HeadMatch::Miss
        } else {
            head
        }
    }

    fn remove(&mut self, matched: HeadMatch) {
        match matched {
            HeadMatch::All => self.state = Remainder::Empty,
            HeadMatch::Literal(literal) => {
                if self.excluded.insert(literal) == HeadCoverage::Whole {
                    self.state = Remainder::Empty;
                }
            }
            HeadMatch::Miss | HeadMatch::Opaque => {}
        }
    }
}

/// A constructor follows unconditional coverage until a guard stops its search.
/// Count the remaining rows so a wildcard never scans the enum.
struct SourceEnumInputs {
    stopped: BTreeMap<CanonicalTarget, CoveredValues>,
    live: usize,
    uncertain: usize,
    current: Option<(CanonicalTarget, PatternExtent<LiteralHead>)>,
}

impl SourceEnumInputs {
    fn new(domain: &SourceEnumDomain, prefix: &CoveragePrefix) -> Self {
        Self {
            stopped: BTreeMap::new(),
            live: if prefix.total {
                0
            } else {
                domain.possible() - prefix.whole_source_variants
            },
            uncertain: 0,
            current: None,
        }
    }

    fn select(&mut self, pattern: &PatternCheck) -> Possibility {
        self.current = pattern.constructor.clone().map(|v| (v, pattern.extent));
        if self.live == 0 {
            return Possibility::Impossible;
        }
        let Some((variant, extent)) = &self.current else {
            return if self.live == self.uncertain {
                Possibility::Unclassified
            } else {
                Possibility::Possible
            };
        };
        match self.stopped.get(variant) {
            Some(row) if row.covers(*extent) => Possibility::Impossible,
            Some(row) if row.overlap_unknown(*extent) => Possibility::Unclassified,
            _ => Possibility::Possible,
        }
    }

    fn remove(&mut self, prefix: &CoveragePrefix, stopped_guard: bool) {
        use std::collections::btree_map::Entry;

        if self.live == 0 {
            return;
        }
        let Some((variant, extent)) = self.current.take() else {
            self.live = 0;
            self.uncertain = 0;
            return;
        };

        // Copy prior literal and structural tests only at the first guard
        // exit for this variant. Ordinary arms are already in the prefix.
        let row = match self.stopped.entry(variant) {
            Entry::Occupied(entry) => {
                let row = entry.into_mut();
                if row.may_cover_remainder() {
                    self.uncertain -= 1;
                }
                row
            }
            Entry::Vacant(entry) if stopped_guard => {
                if matches!(extent, PatternExtent::All) {
                    entry.insert(CoveredValues::Whole);
                    self.live -= 1;
                    return;
                }
                let covered = prefix.variants[entry.key()].clone();
                entry.insert(covered)
            }
            Entry::Vacant(entry) => {
                if prefix.covers_variant(entry.key()) {
                    self.live -= 1;
                }
                return;
            }
        };
        if row.observe(extent, false) == HeadCoverage::Whole {
            self.live -= 1;
        }
        if row.may_cover_remainder() {
            self.uncertain += 1;
        }
    }
}

enum SearchCoverage {
    Flat(MatchDomain, CoveragePrefix),
    Nested(NestedResidualCoverage),
}

impl SearchCoverage {
    fn unreachable(&mut self) -> &mut Option<PatternId> {
        match self {
            Self::Flat(_, prefix) => &mut prefix.first_unreachable,
            Self::Nested(nested) => &mut nested.first_unreachable,
        }
    }
}

enum GuardMatch {
    Heads {
        heads: [HeadMatch; MAX_RESIDUAL_PATHS],
        source: Option<(CanonicalTarget, PatternExtent<LiteralHead>)>,
    },
    Tuple {
        head: HeadMatch,
        row: patterns::ProjectedRow,
    },
}

/// Search visits tests in order, but a guard, a result and an ownership
/// transfer belong to the arm, including when several alternatives match.
pub(super) struct ArmSelection {
    previous_unreachable: Option<PatternId>,
    all_shadowed: bool,
    warnings: usize,
    carrier_start: usize,
    entry: NormalContinuation,
    unconditional: bool,
    constructors: Option<ConstructorSet>,
}

pub(in super::super) struct ArmSearch {
    coverage: SearchCoverage,
    tuple_columns: TupleColumns,
    products: patterns::ProductPatterns,
    pub(super) shadow_warnings: Vec<(PatternId, PatternId)>,
    all_patterns_checked: bool,
    remaining: [RemainingInputs; MAX_RESIDUAL_PATHS],
    source_inputs: Option<Box<SourceEnumInputs>>,
    matched: [HeadMatch; MAX_RESIDUAL_PATHS],
    guarded: Vec<GuardMatch>,
    guard_totality: Option<ProjectionProof>,
    stopped_projection: Option<ProjectionProof>,
    conditional_result: bool,
    unproved_fallthrough: Option<TypecheckCapability>,
    used_variant_inhabitance: bool,
    undecided_variant: Option<TypecheckCapability>,
}

impl ArmSearch {
    pub(super) fn head_count(&self) -> Option<usize> {
        match &self.coverage {
            SearchCoverage::Flat(MatchDomain::Source(domain), _) => Some(domain.possible()),
            SearchCoverage::Flat(MatchDomain::Intrinsic { heads, .. }, _) => Some(
                heads
                    .iter()
                    .filter(|&&h| h != Possibility::Impossible)
                    .count(),
            ),
            SearchCoverage::Nested(nested) => Some(nested.head_count()),
            SearchCoverage::Flat(MatchDomain::Literal | MatchDomain::Open, _) => None,
        }
    }

    pub(in super::super) fn has_open_domain(&self) -> bool {
        matches!(self.coverage, SearchCoverage::Flat(MatchDomain::Open, _))
    }

    pub(super) fn refine_tuple(
        &mut self,
        checker: &mut BodyChecker<'_, '_, '_>,
        tuple: TypeId,
    ) -> Result<TupleRefinement, BodyFlow> {
        if self.all_patterns_checked
            && self.undecided_variant.is_none()
            && matches!(&self.coverage, SearchCoverage::Flat(MatchDomain::Open, prefix)
                if !prefix.total && prefix.first_unreachable.is_none())
        {
            std::mem::take(&mut self.tuple_columns).resolve(checker, tuple)
        } else {
            Ok(TupleRefinement::default())
        }
    }

    pub(in super::super) fn new(domain: MatchDomain) -> Self {
        let [first, second] = domain.impossible_roles();
        let empty = [first, second || domain.roles().is_none(), true, true];
        let prefix = CoveragePrefix::new(&domain);
        Self::with_rows(SearchCoverage::Flat(domain, prefix), empty)
    }

    pub(in super::super) fn nested(
        roles: [CanonicalTarget; 2],
        branches: [ResidualBranch; 2],
        option_roles: Option<[CanonicalTarget; 2]>,
    ) -> Self {
        let nested = NestedResidualCoverage::new(roles, branches, option_roles);
        let empty = nested.empty_rows();
        Self::with_rows(SearchCoverage::Nested(nested), empty)
    }

    fn with_rows(coverage: SearchCoverage, empty: [bool; MAX_RESIDUAL_PATHS]) -> Self {
        Self {
            coverage,
            tuple_columns: TupleColumns::default(),
            source_inputs: None,
            products: patterns::ProductPatterns::default(),
            shadow_warnings: Vec::new(),
            all_patterns_checked: true,
            remaining: empty.map(RemainingInputs::new),
            matched: [HeadMatch::Miss; MAX_RESIDUAL_PATHS],
            guarded: Vec::new(),
            guard_totality: None,
            stopped_projection: None,
            conditional_result: false,
            unproved_fallthrough: None,
            used_variant_inhabitance: false,
            undecided_variant: None,
        }
    }

    pub(in super::super) fn checks_nested(&self) -> bool {
        matches!(self.coverage, SearchCoverage::Nested(_))
    }

    pub(super) fn uses_inhabitance(&self) -> bool {
        self.used_variant_inhabitance
            || match &self.coverage {
                SearchCoverage::Flat(domain, _) => domain.uses_inhabitance(),
                SearchCoverage::Nested(nested) => nested.uses_inhabitance(),
            }
    }

    pub(super) fn pending_leaf(
        &self,
        pattern: &PatternCheck,
        refine_guard: bool,
    ) -> Option<TypeId> {
        match &self.coverage {
            SearchCoverage::Nested(nested) => {
                nested.pending_leaf(pattern, refine_guard, &self.remaining)
            }
            SearchCoverage::Flat(..) => None,
        }
    }

    pub(super) fn pending_final_leaf(&self) -> Option<TypeId> {
        match &self.coverage {
            SearchCoverage::Nested(nested) => nested.pending_final_leaf(),
            SearchCoverage::Flat(..) => None,
        }
    }

    pub(super) fn needs_witness(&self, pattern: &PatternCheck) -> bool {
        matches!(&self.coverage, SearchCoverage::Nested(nested) if nested.needs_witness(pattern))
    }

    pub(super) fn check_leaf(&mut self, ty: TypeId, domain: PayloadDomain) {
        if let SearchCoverage::Nested(nested) = &mut self.coverage {
            nested.check_leaf(ty, domain, &mut self.remaining);
        }
    }

    pub(super) fn skip_unchecked_pattern(&mut self) {
        self.all_patterns_checked = false;
        self.reset_guard();
        self.clear_matches();
    }

    fn clear_matches(&mut self) {
        self.matched = [HeadMatch::Miss; MAX_RESIDUAL_PATHS];
        self.conditional_result = false;
    }

    fn reset_guard(&mut self) {
        self.products.begin_arm();
        self.guarded.clear();
        self.guard_totality = None;
    }

    pub(super) fn begin_arm(&mut self) -> ArmSelection {
        self.reset_guard();
        ArmSelection {
            previous_unreachable: self.coverage.unreachable().take(),
            all_shadowed: true,
            warnings: self.shadow_warnings.len(),
            carrier_start: match &self.coverage {
                SearchCoverage::Flat(_, prefix) => prefix.carriers.as_ref().map_or(0, Vec::len),
                _ => 0,
            },
            entry: NormalContinuation::Absent,
            unconditional: false,
            constructors: Some(ConstructorSet([false; 2])),
        }
    }

    pub(super) fn include_alternative(
        &mut self,
        selection: &mut ArmSelection,
        entry: NormalContinuation,
        guarded: bool,
        projection: patterns::ProjectedRow,
    ) {
        selection.all_shadowed &= self.coverage.unreachable().take().is_some();
        selection.constructors = selection
            .constructors
            .zip(self.whole_constructors())
            .map(|(a, b)| ConstructorSet(std::array::from_fn(|i| a.0[i] || b.0[i])));
        if entry.is_present() {
            selection.entry = entry;
            selection.unconditional |= !self.conditional_result;
        }
        if !guarded {
            self.tuple_columns.record(projection);
            self.remove_matches(false);
        } else if matches!(
            projection,
            patterns::ProjectedRow::Column { .. }
                | patterns::ProjectedRow::Proof(ProjectionProof::MissingInhabitance)
        ) {
            // Even a shadowed alternative contributes to the written pattern's
            // union. Only the intersection with remaining inputs can enter it.
            self.guarded.push(GuardMatch::Tuple {
                head: self.matched[0],
                row: projection,
            });
        } else if entry.is_present() {
            self.guarded.push(GuardMatch::Heads {
                heads: self.matched,
                source: self
                    .source_inputs
                    .as_mut()
                    .and_then(|inputs| inputs.current.take()),
            });
        }
    }

    pub(super) fn finish_arm(
        &mut self,
        selection: ArmSelection,
        pattern: PatternId,
        multiple: bool,
    ) -> (NormalContinuation, Option<ConstructorSet>) {
        *self.coverage.unreachable() = selection
            .previous_unreachable
            .or(selection.all_shadowed.then_some(pattern));
        self.conditional_result = selection.entry.is_present() && !selection.unconditional;
        if !selection.entry.is_present() {
            self.guarded.clear();
        }
        if multiple {
            // Containment of one alternative is not containment of the arm.
            self.shadow_warnings.truncate(selection.warnings);
            if let SearchCoverage::Flat(_, prefix) = &mut self.coverage
                && let Some(carriers) = &mut prefix.carriers
            {
                let mut combined = CarrierArm {
                    may_select_present: false,
                    binding: None,
                };
                for fact in carriers.drain(selection.carrier_start..) {
                    combined.may_select_present |= fact.may_select_present;
                    combined.binding = combined.binding.or(fact.binding);
                }
                carriers.push(combined);
            }
        }
        (selection.entry, selection.constructors)
    }

    pub(super) fn enter(
        &mut self,
        arm: &eglur_hir::MatchArm,
        pattern: PatternCheck,
        product: Option<patterns::ProductRow>,
        witness: (Possibility, bool),
        restriction: VariantRestriction,
    ) -> NormalContinuation {
        let overlap = self
            .products
            .observe(product, pattern.constructor.as_ref(), arm);
        match restriction {
            VariantRestriction::Impossible => {
                match &mut self.coverage {
                    SearchCoverage::Flat(_, prefix) => {
                        prefix.first_unreachable.get_or_insert(arm.pattern);
                    }
                    SearchCoverage::Nested(nested) => nested.exclude_arm(arm.pattern),
                }
                self.used_variant_inhabitance = true;
                self.clear_matches();
                return NormalContinuation::Absent;
            }
            VariantRestriction::Undecided(capability) => {
                self.undecided_variant = Some(capability);
            }
            VariantRestriction::AnalyzedPossible => self.used_variant_inhabitance = true,
            VariantRestriction::None => {}
        }
        if arm.guard.is_some()
            && let SearchCoverage::Flat(MatchDomain::Source(en), prefix) = &self.coverage
        {
            self.source_inputs
                .get_or_insert_with(|| Box::new(SourceEnumInputs::new(en, prefix)));
        }
        let totality = pattern.field_totality();
        let source_entry = self
            .source_inputs
            .as_mut()
            .map(|inputs| inputs.select(&pattern));
        let (heads, shadowed_by_prefix, mut conditional) = match &mut self.coverage {
            SearchCoverage::Flat(domain, prefix) if source_entry.is_some() => {
                let mut heads = [HeadMatch::Miss; MAX_RESIDUAL_PATHS];
                if source_entry != Some(Possibility::Impossible) {
                    heads[0] = pattern.extent.into();
                }
                let shadowed = prefix.observe(domain, arm, pattern, overlap.repeated);
                (heads, shadowed, false)
            }
            SearchCoverage::Flat(domain, prefix) => {
                let head = |i| match (domain.roles(), &pattern.constructor) {
                    (Some(roles), Some(v)) if *v != roles[i] => HeadMatch::Miss,
                    (None, Some(_)) => HeadMatch::Opaque,
                    _ => pattern.extent.into(),
                };
                let heads = [head(0), head(1), HeadMatch::Miss, HeadMatch::Miss];
                let unclassified = domain.residual_refinement().is_some_and(|rows| {
                    rows.witness(|i| {
                        let row = prefix.variants.get(&rows.roles[i]);
                        if heads[i] == HeadMatch::Miss || matches!(row, Some(CoveredValues::Whole))
                        {
                            Possibility::Impossible
                        } else if rows.heads.contains(&Possibility::Unclassified)
                            && row.is_some_and(|r| r.overlap_unknown(pattern.extent))
                        {
                            // This row may be exhausted, leaving only a constructor
                            // whose payload inhabitance is not known.
                            Possibility::Unclassified
                        } else {
                            Possibility::Possible
                        }
                    }) == Possibility::Unclassified
                });
                let shadowed = prefix.observe(domain, arm, pattern, overlap.repeated);
                (heads, shadowed, unclassified)
            }
            SearchCoverage::Nested(nested) => {
                let (heads, entry, normal) = nested.observe(
                    arm,
                    &pattern,
                    &self.remaining,
                    witness,
                    overlap.repeated,
                    overlap.stopped,
                );
                (
                    heads,
                    entry == Possibility::Impossible,
                    normal == Possibility::Unclassified,
                )
            }
        };
        self.matched = std::array::from_fn(|i| self.remaining[i].intersect(heads[i]));
        if shadowed_by_prefix || overlap.stopped {
            // A guard in a shadowed arm cannot stop the search for later arms.
            self.clear_matches();
            return NormalContinuation::Absent;
        }
        self.used_variant_inhabitance |=
            self.stopped_projection == Some(ProjectionProof::Inhabitance);
        if let Some(earlier) = overlap.covered_by {
            self.shadow_warnings.push((arm.pattern, earlier));
        }
        if let SearchCoverage::Flat(domain, prefix) = &mut self.coverage
            && let Some(rows) = domain.residual_refinement()
        {
            conditional |= rows.witness(|i| match (self.matched[i], self.remaining[i].state) {
                (HeadMatch::Miss, _) | (_, Remainder::Empty) => Possibility::Impossible,
                (_, Remainder::Uncertain) => Possibility::Unclassified,
                (_, Remainder::Open) => Possibility::Possible,
            }) == Possibility::Unclassified;
            prefix.unclassified_entry |= conditional;
        }
        let can_enter = self.matched != [HeadMatch::Miss; MAX_RESIDUAL_PATHS];
        if can_enter
            && arm.guard.is_some()
            && self.has_open_domain()
            && let Some(proof) = totality
        {
            self.guard_totality = Some(self.guard_totality.map_or(proof, |p| p.min(proof)));
        }
        let uncertain_fallthrough = can_enter
            && (source_entry == Some(Possibility::Unclassified)
                || self
                    .matched
                    .iter()
                    .zip(&self.remaining)
                    .all(|(matched, rest)| {
                        *matched == HeadMatch::Miss || rest.state == Remainder::Uncertain
                    }));
        self.conditional_result = conditional
            || uncertain_fallthrough
            || matches!(restriction, VariantRestriction::Undecided(_));
        // Later guards can close the rest of the search, but cannot resolve
        // an earlier arm's entry. Retain the missing evidence at that entry.
        if uncertain_fallthrough && self.unproved_fallthrough.is_none() {
            self.unproved_fallthrough = Some(
                if self.stopped_projection == Some(ProjectionProof::MissingInhabitance) {
                    TypecheckCapability::AnalyzeInhabitance
                } else {
                    self.missing_entry_proof()
                },
            );
        }
        if can_enter {
            NormalContinuation::Present
        } else {
            NormalContinuation::Absent
        }
    }

    fn whole_constructors(&self) -> Option<ConstructorSet> {
        let heads = match &self.coverage {
            SearchCoverage::Flat(domain, _) => {
                domain.roles()?;
                [self.matched[0], self.matched[1]]
            }
            SearchCoverage::Nested(nested) => nested.outer_heads(self.matched)?,
        };
        heads
            .iter()
            .all(|head| matches!(head, HeadMatch::Miss | HeadMatch::All))
            .then(|| ConstructorSet(heads.map(|head| head == HeadMatch::All)))
    }

    pub(super) fn stop_matched(
        &mut self,
        checker: &mut BodyChecker<'_, '_, '_>,
    ) -> Result<(), BodyFlow> {
        if self.guarded.is_empty() {
            return Ok(());
        }
        self.products.stop_guard();
        let mut columns = TupleColumns::default();
        if let Some(proof) = self.guard_totality.take() {
            columns.record(patterns::ProjectedRow::Proof(proof));
        }
        for matched in std::mem::take(&mut self.guarded) {
            match matched {
                GuardMatch::Heads { heads, source } => {
                    self.matched = heads;
                    if let Some(inputs) = &mut self.source_inputs {
                        inputs.current = source;
                    }
                }
                GuardMatch::Tuple { head, row } => {
                    columns.record(row);
                    self.matched = [HeadMatch::Miss; MAX_RESIDUAL_PATHS];
                    self.matched[0] = head;
                }
            }
            self.remove_matches(true);
        }
        // Only an exiting guard can close ordered flow. Its alternatives
        // never contribute to unconditional coverage or another guard.
        if let Some(proof) = columns.guard_totality(checker)? {
            self.stopped_projection = Some(proof);
            if proof != ProjectionProof::MissingInhabitance {
                self.remaining[0].remove(HeadMatch::All);
            }
        }
        Ok(())
    }

    fn remove_matches(&mut self, stopped_guard: bool) {
        if let (SearchCoverage::Flat(_, prefix), Some(inputs)) =
            (&self.coverage, &mut self.source_inputs)
        {
            if self.matched[0] != HeadMatch::Miss {
                inputs.remove(prefix, stopped_guard);
            }
        } else {
            for (remaining, matched) in self.remaining.iter_mut().zip(self.matched) {
                remaining.remove(matched);
                if stopped_guard && matched == HeadMatch::Opaque {
                    remaining.state = Remainder::Uncertain;
                }
            }
        }
    }

    pub(super) fn conditional_result(&self) -> bool {
        self.conditional_result
    }

    pub(super) fn missing_entry_proof(&self) -> TypecheckCapability {
        if let Some(capability) = self.undecided_variant {
            return capability;
        }
        if let Some(missing) = self.unproved_fallthrough {
            return missing;
        }
        if let SearchCoverage::Flat(domain, _) = &self.coverage
            && let Some(rows) = domain.residual_refinement()
        {
            return rows.missing;
        }
        TypecheckCapability::AnalyzePatternCoverage
    }

    pub(super) fn finish(self, refinement: TupleRefinement) -> Option<CheckedMatchPatterns> {
        self.all_patterns_checked.then(|| {
            let mut checked = match self.coverage {
                SearchCoverage::Flat(domain, prefix) => prefix.finish(&domain),
                SearchCoverage::Nested(nested) => nested.finish(),
            };
            checked.coverage = refinement.apply(checked.coverage);
            if let Some(capability) = self.undecided_variant
                && !matches!(checked.coverage, Coverage::Unreachable(_))
                && (capability == TypecheckCapability::AnalyzeInhabitance
                    || matches!(checked.coverage, Coverage::Exhaustive))
            {
                checked.coverage = Coverage::Unknown(capability);
            }
            if let Some(missing) = self.unproved_fallthrough
                && matches!(checked.coverage, Coverage::Exhaustive)
            {
                checked.coverage = Coverage::Unknown(missing);
            }
            checked
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn assert_enum_match(source: &str, expected: Result<&[bool], &str>) {
        use crate::body_types::checker::test_support::with_checker;
        use eglur_diagnostics::Severity;

        with_checker(source, |checker| {
            checker.check_all().unwrap();
            assert_eq!(checker.recorder.unavailable_count(), 0, "{source}");

            let diagnostics =
                std::mem::replace(checker.diagnostics, DiagnosticStore::new()).finalize(None);
            let errors = diagnostics
                .diagnostics()
                .iter()
                .filter(|d| d.severity() == Severity::Error)
                .map(|d| d.code().as_str())
                .collect::<Vec<_>>();
            assert_eq!(errors, expected.err().as_slice(), "{source}");

            if let Ok(entries) = expected {
                let arms = checker
                    .match_arms
                    .values()
                    .next()
                    .unwrap_or_else(|| panic!("missing arm facts: {source}"));
                assert_eq!(
                    arms.iter().map(|a| a.can_enter()).collect::<Vec<_>>(),
                    entries,
                    "{source}"
                );
            }
        });
    }

    #[test]
    fn enum_guard_prefixes_match_concrete_input_sets() {
        use std::fmt::Write;

        #[derive(Clone, Copy)]
        enum Guard {
            Absent,
            Conditional,
            EarlyReturn,
        }

        // Each bit is a value: A(false), A(true), B(false), B(true). Dead has none.
        let patterns = [
            ("Tag::A(false)", 0b0001),
            ("Tag::A(true)", 0b0010),
            ("Tag::A(_)", 0b0011),
            ("Tag::B(false)", 0b0100),
            ("Tag::B(true)", 0b1000),
            ("Tag::B(_)", 0b1100),
            ("Tag::A(false) | Tag::B(true)", 0b1001),
            ("Tag::B(true) | Tag::B(false)", 0b1100),
            ("Tag::A(true) | Tag::A(_) | Tag::A(true)", 0b0011),
            ("_", 0b1111),
        ];
        let arms = patterns
            .into_iter()
            .flat_map(|(pat, set)| {
                [Guard::Absent, Guard::Conditional, Guard::EarlyReturn]
                    .map(|guard| (pat, set, guard))
            })
            .collect::<Vec<_>>();

        for &first in &arms {
            for &second in &arms {
                let mut source = String::from(
                    "enum Tag { A(Bool)\nB(Bool)\nDead(Never) }\n\
                     fn test(n: i64) -> Bool = true\n\
                     fn pick(x: Tag, flag: Bool) -> i64 = match x {\n",
                );
                let mut live = 0b1111;
                let mut uncovered = live;
                let mut shadowed = false;
                let mut entries = Vec::new();

                for (pat, set, guard) in [first, second] {
                    entries.push(live & set != 0);
                    shadowed |= uncovered & set == 0;
                    let suffix = match guard {
                        Guard::Absent => {
                            live &= !set;
                            uncovered &= !set;
                            ""
                        }
                        Guard::Conditional => " if flag",
                        Guard::EarlyReturn => {
                            live &= !set;
                            " if test({ return 7 })"
                        }
                    };
                    writeln!(source, "{pat}{suffix} => 1,").unwrap();
                }

                // Probe every legal next pattern without consuming any more inputs.
                for (pat, set) in patterns {
                    if uncovered & set != 0 {
                        writeln!(source, "{pat} if flag => 2,").unwrap();
                        entries.push(live & set != 0);
                    }
                }
                if uncovered != 0 {
                    if !shadowed {
                        // Even a guard that always returns cannot close the match.
                        assert_enum_match(&format!("{source}}}\n"), Err("MATCH_NON_EXHAUSTIVE"));
                    }
                    source.push_str("_ => 3\n");
                    entries.push(live != 0);
                }
                source.push_str("}\n");

                if shadowed {
                    assert_enum_match(&source, Err("MATCH_UNREACHABLE_ARM"));
                } else {
                    assert_enum_match(&source, Ok(&entries));
                }
            }
        }
    }

    #[test]
    fn every_value_of_a_narrower_integer_type_cannot_close_the_scrutinee_domain() {
        let patterns: Vec<_> = (u8::MIN..=u8::MAX)
            .map(|n| {
                PatternCheck::leaf(PatternExtent::Literal(LiteralHead {
                    value: PatternValue::Integer(
                        IntegerValue::new(PrimitiveType::U8, n.into()).unwrap(),
                    ),
                    exact_domain: false,
                }))
            })
            .collect();
        let mut head = CoveredValues::default();
        for pattern in &patterns {
            assert!(head.observe(pattern.extent, false) == HeadCoverage::Partial);
        }
        assert!(head.observe(patterns[0].extent, true) == HeadCoverage::AlreadyCovered);
    }
}
