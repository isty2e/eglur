use super::*;
use std::collections::HashMap;

/// Number only distinctions made by written tests. Unguarded coverage and
/// guard-false flow use the same typed values but count different arms.
#[derive(Default)]
pub(in super::super) struct MatchPartition {
    heads: BTreeMap<Option<CanonicalTarget>, Row>,
    wildcards: Vec<usize>,
}

#[derive(Default)]
struct Row {
    values: LiteralValues,
    cells: HashMap<PatternValue, usize>,
    complete: bool,
    tests: Vec<(usize, PatternExtent<usize>)>,
}

impl MatchPartition {
    pub(in super::super) fn observe(&mut self, arm: usize, pattern: &PatternCheck) {
        if pattern.constructor.is_none() && matches!(pattern.extent, PatternExtent::All) {
            self.wildcards.push(arm);
            return;
        }
        let row = self.heads.entry(pattern.constructor.clone()).or_default();
        let extent = match pattern.extent {
            PatternExtent::Literal(lit) => {
                let next = row.cells.len();
                let index = *row.cells.entry(lit.value).or_insert(next);
                row.complete |= row.values.insert(lit) == HeadCoverage::Whole;
                PatternExtent::Literal(index)
            }
            PatternExtent::All => PatternExtent::All,
            PatternExtent::Partial | PatternExtent::WithKnownMiss => PatternExtent::Partial,
        };
        row.tests.push((arm, extent));
    }

    pub(in super::super) fn finish(self, heads: Option<usize>, arms: &mut [MatchArmControl]) {
        // All unwritten constructors have the same behavior. Within a written
        // head reserve one residual cell unless its literals cover the domain.
        let mut start = usize::from(heads.is_some_and(|count| count > self.heads.len()));
        for row in self.heads.into_values() {
            let end = start + row.cells.len() + usize::from(!row.complete);
            for (index, extent) in row.tests {
                arms[index].tests.push(match extent {
                    PatternExtent::Literal(cell) => MatchTest {
                        start: start + cell,
                        end: start + cell + 1,
                        partial: false,
                    },
                    _ => MatchTest {
                        start,
                        end,
                        partial: !matches!(extent, PatternExtent::All),
                    },
                });
            }
            start = end;
        }
        for index in self.wildcards {
            arms[index].tests.push(MatchTest {
                start: 0,
                end: start.max(1),
                partial: false,
            });
        }
    }
}
