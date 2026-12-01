use super::*;

pub(in super::super) enum Coverage {
    Exhaustive,
    Unreachable(PatternId),
    NonExhaustive,
    Unknown,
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

#[derive(Default)]
struct LiteralValues {
    bools: u8,
    integers: BTreeMap<PrimitiveType, BTreeSet<i128>>,
    strings: BTreeSet<PatternStringId>,
}

impl LiteralValues {
    fn contains(&self, value: PatternValue) -> bool {
        match value {
            PatternValue::Bool(b) => self.bools & (1 << u8::from(b)) != 0,
            PatternValue::Integer(n) => self
                .integers
                .get(&n.primitive())
                .is_some_and(|vs| vs.contains(&n.value())),
            PatternValue::String(s) => self.strings.contains(&s),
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
            PatternValue::String(s) => (self.strings.insert(s), false),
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

enum CoveredValues {
    Open(LiteralValues),
    Whole,
}

impl Default for CoveredValues {
    fn default() -> Self {
        Self::Open(LiteralValues::default())
    }
}

impl CoveredValues {
    fn observe(&mut self, extent: PatternExtent<LiteralHead>, guarded: bool) -> HeadCoverage {
        let Self::Open(values) = self else {
            return HeadCoverage::AlreadyCovered;
        };
        let head = match extent {
            PatternExtent::Literal(literal) if guarded && values.contains(literal.value) => {
                HeadCoverage::AlreadyCovered
            }
            _ if guarded => HeadCoverage::Partial,
            PatternExtent::Literal(literal) => values.insert(literal),
            PatternExtent::All => HeadCoverage::Whole,
            PatternExtent::Partial => HeadCoverage::Opaque,
        };
        if head == HeadCoverage::Whole {
            *self = Self::Whole;
        }
        head
    }
}

struct CoveragePrefix {
    bare: CoveredValues,
    variants: BTreeMap<CanonicalTarget, CoveredValues>,
    total: bool,
    known_scalar_remainder: bool,
    first_unreachable: Option<PatternId>,
    carriers: Option<Vec<CarrierArm>>,
}

impl CoveragePrefix {
    fn new(domain: &MatchDomain) -> Self {
        let mut variants = BTreeMap::new();
        if let Some(roles) = &domain.constructors {
            for (role, impossible) in roles.iter().zip(domain.impossible) {
                if impossible {
                    variants.insert(role.clone(), CoveredValues::Whole);
                }
            }
        }
        Self {
            bare: CoveredValues::default(),
            variants,
            total: domain.constructors.is_some() && domain.impossible == [true, true],
            known_scalar_remainder: domain.known_literal_domain,
            first_unreachable: None,
            carriers: (domain.carrier && domain.constructors.is_some()).then(Vec::new),
        }
    }

    fn covers_variant(&self, variant: &CanonicalTarget) -> bool {
        matches!(self.variants.get(variant), Some(CoveredValues::Whole))
    }

    fn observe(
        &mut self,
        domain: &MatchDomain,
        arm: &eglur_hir::MatchArm,
        pattern: PatternCheck,
    ) -> bool {
        let roles = domain.constructors.as_ref();
        if let (Some(roles), Some(facts)) = (roles, &mut self.carriers) {
            let present_covered =
                matches!(self.variants.get(&roles[0]), Some(CoveredValues::Whole));
            if let Some(fact) = pattern.carrier_arm(roles.each_ref(), present_covered) {
                facts.push(fact);
            } else {
                self.carriers = None;
            }
        }

        let bare = pattern.constructor.is_none();
        let values = match pattern.constructor {
            Some(variant) => self.variants.entry(variant).or_default(),
            None => &mut self.bare,
        };
        let head = values.observe(pattern.extent, arm.guard.is_some());
        let shadowed = self.total || head == HeadCoverage::AlreadyCovered;
        if shadowed {
            self.first_unreachable.get_or_insert(arm.pattern);
        }
        match head {
            HeadCoverage::Whole => {
                self.total |=
                    bare || roles.is_some_and(|rs| rs.iter().all(|v| self.covers_variant(v)));
            }
            HeadCoverage::Opaque => self.known_scalar_remainder = false,
            HeadCoverage::AlreadyCovered | HeadCoverage::Partial => {}
        }
        shadowed
    }

    fn finish(self, domain: &MatchDomain) -> CheckedMatchPatterns {
        let coverage = if let Some(pattern) = self.first_unreachable {
            Coverage::Unreachable(pattern)
        } else if self.total {
            Coverage::Exhaustive
        } else if domain.constructors.is_some() || self.known_scalar_remainder {
            Coverage::NonExhaustive
        } else {
            Coverage::Unknown
        };
        CheckedMatchPatterns {
            carriers: self.carriers,
            coverage,
        }
    }
}

/// Coverage ignores guards. Ordered evaluation also removes matched inputs when a guard cannot return.
pub(in super::super) struct MatchDomain {
    pub(in super::super) constructors: Option<[CanonicalTarget; 2]>,
    pub(in super::super) known_literal_domain: bool,
    pub(in super::super) impossible: [bool; 2],
    pub(in super::super) carrier: bool,
}

#[derive(Clone, Copy, Eq, PartialEq)]
enum HeadMatch {
    Miss,
    Opaque,
    Literal(LiteralHead),
    All,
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

pub(super) struct ArmSearch {
    pub(super) domain: MatchDomain,
    coverage: CoveragePrefix,
    all_patterns_checked: bool,
    remaining: [RemainingInputs; 2],
    matched: [HeadMatch; 2],
    uncertain_entry: bool,
}

impl ArmSearch {
    pub(super) fn new(domain: MatchDomain) -> Self {
        let [first, second] = domain.impossible;
        Self {
            coverage: CoveragePrefix::new(&domain),
            all_patterns_checked: true,
            remaining: [
                RemainingInputs::new(first),
                RemainingInputs::new(second || domain.constructors.is_none()),
            ],
            domain,
            matched: [HeadMatch::Miss; 2],
            uncertain_entry: false,
        }
    }

    pub(super) fn skip_unchecked_pattern(&mut self) {
        self.all_patterns_checked = false;
        self.clear_matches();
    }

    fn clear_matches(&mut self) {
        self.matched = [HeadMatch::Miss; 2];
        self.uncertain_entry = false;
    }

    pub(super) fn enter(
        &mut self,
        arm: &eglur_hir::MatchArm,
        pattern: PatternCheck,
    ) -> NormalContinuation {
        self.matched = std::array::from_fn(|i| {
            let head = match (&self.domain.constructors, &pattern.constructor) {
                (Some(roles), Some(v)) if *v != roles[i] => HeadMatch::Miss,
                (None, Some(_)) => HeadMatch::Opaque,
                _ => match pattern.extent {
                    PatternExtent::All => HeadMatch::All,
                    PatternExtent::Literal(literal) => HeadMatch::Literal(literal),
                    PatternExtent::Partial => HeadMatch::Opaque,
                },
            };
            self.remaining[i].intersect(head)
        });
        let shadowed_by_prefix = self.coverage.observe(&self.domain, arm, pattern);
        if shadowed_by_prefix {
            // A guard in a shadowed arm cannot stop the search for later arms.
            self.clear_matches();
            return NormalContinuation::Absent;
        }
        let can_enter = self.matched != [HeadMatch::Miss; 2];
        self.uncertain_entry = can_enter
            && self
                .matched
                .iter()
                .zip(&self.remaining)
                .all(|(matched, rest)| {
                    *matched == HeadMatch::Miss || rest.state == Remainder::Uncertain
                });
        if can_enter {
            NormalContinuation::Present
        } else {
            NormalContinuation::Absent
        }
    }

    pub(super) fn whole_constructors(&self) -> Option<ConstructorSet> {
        self.domain.constructors.as_ref()?;
        self.matched
            .iter()
            .all(|head| matches!(head, HeadMatch::Miss | HeadMatch::All))
            .then(|| ConstructorSet(self.matched.map(|head| head == HeadMatch::All)))
    }

    pub(super) fn keep_misses(&mut self) {
        for (remaining, matched) in self.remaining.iter_mut().zip(self.matched) {
            remaining.remove(matched);
        }
    }

    pub(super) fn stop_matched(&mut self) {
        self.keep_misses();
        for (remaining, matched) in self.remaining.iter_mut().zip(self.matched) {
            if matched == HeadMatch::Opaque {
                remaining.state = Remainder::Uncertain;
            }
        }
    }

    pub(super) fn uncertain_entry(&self) -> bool {
        self.uncertain_entry
    }

    pub(super) fn finish(self) -> Option<CheckedMatchPatterns> {
        self.all_patterns_checked
            .then(|| self.coverage.finish(&self.domain))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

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
