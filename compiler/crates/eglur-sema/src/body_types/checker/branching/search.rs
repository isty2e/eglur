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
    Repeated,
    Whole,
    Partial,
    Opaque,
}

#[derive(Default)]
struct UnconditionalHeads<'a> {
    integers: BTreeMap<(Option<&'a CanonicalTarget>, PrimitiveType), BTreeSet<i128>>,
}

impl<'a> UnconditionalHeads<'a> {
    fn observe(&mut self, pattern: &'a PatternCheck, guarded: bool) -> HeadCoverage {
        match pattern.extent {
            PatternExtent::Integer {
                value,
                exact_domain,
            } => {
                let key = (pattern.constructor.as_ref(), value.primitive());
                if guarded {
                    return if self
                        .integers
                        .get(&key)
                        .is_some_and(|values| values.contains(&value.value()))
                    {
                        HeadCoverage::Repeated
                    } else {
                        HeadCoverage::Partial
                    };
                }

                let values = self.integers.entry(key).or_default();
                if !values.insert(value.value()) {
                    HeadCoverage::Repeated
                } else if !exact_domain {
                    HeadCoverage::Opaque
                } else if covers_integer_domain(values, value) {
                    HeadCoverage::Whole
                } else {
                    HeadCoverage::Partial
                }
            }
            _ if guarded => HeadCoverage::Partial,
            PatternExtent::All => HeadCoverage::Whole,
            PatternExtent::Partial => HeadCoverage::Opaque,
        }
    }
}

impl MatchDomain {
    pub(super) fn check_patterns(
        &self,
        arms: &[eglur_hir::MatchArm],
        patterns: &[PatternCheck],
    ) -> CheckedMatchPatterns {
        assert_eq!(arms.len(), patterns.len(), "all arms passed pattern typing");
        let impossible = self.impossible;
        let universe = self.constructors.as_ref().map(|roles| roles.each_ref());
        let mut carrier_arms =
            (self.carrier && universe.is_some()).then(|| Vec::with_capacity(arms.len()));
        let mut total = universe.is_some() && impossible == [true, true];
        let mut variants = BTreeSet::new();
        if let Some(roles) = universe {
            for (role, impossible) in roles.into_iter().zip(impossible) {
                if impossible {
                    variants.insert(role.clone());
                }
            }
        }

        let mut heads = UnconditionalHeads::default();
        let mut known_scalar_remainder = self.scalar_integer;
        let mut first_unreachable = None;
        for (arm, pattern) in arms.iter().zip(patterns) {
            let constructor = pattern.constructor.as_ref();
            let head = heads.observe(pattern, arm.guard.is_some());
            if total
                || constructor.is_some_and(|v| variants.contains(v))
                || head == HeadCoverage::Repeated
            {
                first_unreachable.get_or_insert(arm.pattern);
            }
            if let (Some(roles), Some(facts)) = (universe, &mut carrier_arms) {
                if let Some(fact) = pattern.carrier_arm(roles, &variants) {
                    facts.push(fact);
                } else {
                    carrier_arms = None;
                }
            }
            match head {
                HeadCoverage::Whole => {
                    if let Some(variant) = constructor {
                        variants.insert(variant.clone());
                        total |= universe
                            .is_some_and(|roles| roles.into_iter().all(|v| variants.contains(v)));
                    } else {
                        total = true;
                    }
                }
                HeadCoverage::Opaque => known_scalar_remainder = false,
                HeadCoverage::Repeated | HeadCoverage::Partial => {}
            }
        }
        let coverage = if let Some(pattern) = first_unreachable {
            Coverage::Unreachable(pattern)
        } else if total {
            Coverage::Exhaustive
        } else if universe.is_some() || known_scalar_remainder {
            Coverage::NonExhaustive
        } else {
            Coverage::Unknown
        };
        CheckedMatchPatterns {
            carriers: carrier_arms,
            coverage,
        }
    }
}

/// Coverage ignores guards. Ordered evaluation also removes matched inputs when a guard cannot return.
pub(in super::super) struct MatchDomain {
    pub(in super::super) constructors: Option<[CanonicalTarget; 2]>,
    pub(in super::super) scalar_integer: bool,
    pub(in super::super) impossible: [bool; 2],
    pub(in super::super) carrier: bool,
}

// Callers group validated, distinct values by primitive and constructor.
fn covers_integer_domain(values: &BTreeSet<i128>, value: IntegerValue) -> bool {
    let (min, max) = value
        .primitive()
        .integer_bounds()
        .expect("validated integer");
    values.len() as i128 == max - min + 1
}

#[derive(Clone, Copy, Eq, PartialEq)]
enum HeadMatch {
    Miss,
    Opaque,
    Integer(IntegerValue),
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
    excluded_integers: BTreeSet<i128>,
}

impl RemainingInputs {
    fn new(empty: bool) -> Self {
        Self {
            state: if empty {
                Remainder::Empty
            } else {
                Remainder::Open
            },
            excluded_integers: BTreeSet::new(),
        }
    }

    fn intersect(&self, head: HeadMatch) -> HeadMatch {
        if self.state == Remainder::Empty
            || matches!(head, HeadMatch::Integer(n) if self.excluded_integers.contains(&n.value()))
        {
            HeadMatch::Miss
        } else {
            head
        }
    }

    fn remove(&mut self, matched: HeadMatch) {
        match matched {
            HeadMatch::All => self.state = Remainder::Empty,
            HeadMatch::Integer(n) => {
                self.excluded_integers.insert(n.value());
                if covers_integer_domain(&self.excluded_integers, n) {
                    self.state = Remainder::Empty;
                }
            }
            HeadMatch::Miss | HeadMatch::Opaque => {}
        }
    }
}

pub(super) struct ArmSearch {
    pub(super) domain: MatchDomain,
    remaining: [RemainingInputs; 2],
    matched: [HeadMatch; 2],
    uncertain_entry: bool,
}

impl ArmSearch {
    pub(super) fn new(domain: MatchDomain) -> Self {
        let [first, second] = domain.impossible;
        Self {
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
        self.matched = [HeadMatch::Miss; 2];
        self.uncertain_entry = false;
    }

    pub(super) fn enter(&mut self, pattern: &PatternCheck) -> NormalContinuation {
        self.matched = std::array::from_fn(|i| {
            let head = match (&self.domain.constructors, &pattern.constructor) {
                (Some(roles), Some(v)) if *v != roles[i] => HeadMatch::Miss,
                (None, Some(_)) => HeadMatch::Opaque,
                _ => match pattern.extent {
                    PatternExtent::All => HeadMatch::All,
                    PatternExtent::Integer {
                        value,
                        exact_domain: true,
                    } => HeadMatch::Integer(value),
                    PatternExtent::Integer { .. } | PatternExtent::Partial => HeadMatch::Opaque,
                },
            };
            self.remaining[i].intersect(head)
        });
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
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn every_value_of_a_narrower_integer_type_cannot_close_the_scrutinee_domain() {
        let patterns: Vec<_> = (u8::MIN..=u8::MAX)
            .map(|n| {
                PatternCheck::leaf(PatternExtent::Integer {
                    value: IntegerValue::new(PrimitiveType::U8, n.into()).unwrap(),
                    exact_domain: false,
                })
            })
            .collect();
        let mut heads = UnconditionalHeads::default();
        for pattern in &patterns {
            assert!(heads.observe(pattern, false) == HeadCoverage::Opaque);
        }
        assert!(heads.observe(&patterns[0], true) == HeadCoverage::Repeated);
    }
}
