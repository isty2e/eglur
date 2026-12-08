use super::*;

#[derive(Default)]
pub(in super::super) struct TupleRefinement {
    verdict: Option<FieldVerdict>,
    pub(in super::super) used_inhabitance: bool,
}

enum FieldVerdict {
    Complete,
    Gap,
    NeedsInhabitance,
}

impl TupleRefinement {
    pub(super) fn apply(self, outer: Coverage) -> Coverage {
        match (outer, self.verdict) {
            (Coverage::Unknown(TypecheckCapability::AnalyzePatternCoverage), Some(verdict)) => {
                match verdict {
                    FieldVerdict::Complete => Coverage::Exhaustive,
                    FieldVerdict::Gap => Coverage::NonExhaustive,
                    FieldVerdict::NeedsInhabitance => {
                        Coverage::Unknown(TypecheckCapability::AnalyzeInhabitance)
                    }
                }
            }
            (outer, _) => outer,
        }
    }
}

#[derive(Default)]
pub(in super::super) struct TupleColumns(BTreeMap<usize, Column>);

struct Column {
    ty: TypeId,
    tests: Vec<(usize, Option<CanonicalTarget>, PatternExtent<LiteralHead>)>,
}

impl TupleColumns {
    pub(in super::super) fn record(&mut self, arm: usize, test: patterns::FieldTest) {
        let column = self.0.entry(test.slot).or_insert_with(|| Column {
            ty: test.ty,
            tests: Vec::new(),
        });
        column.tests.push((arm, test.constructor, test.extent));
    }

    pub(in super::super) fn resolve(
        self,
        checker: &mut BodyChecker<'_, '_, '_>,
        tuple: TypeId,
        arms: &[eglur_hir::MatchArm],
    ) -> Result<TupleRefinement, BodyFlow> {
        if self.0.is_empty() {
            return Ok(TupleRefinement::default());
        }
        let unguarded = arms.iter().filter(|arm| arm.guard.is_none()).count();
        let mut missing_inhabitance = false;
        for column in self.0.into_values() {
            let Some(domain) = checker.tuple_field_domain(column.ty)? else {
                missing_inhabitance = true;
                continue;
            };
            if matches!(domain, MatchDomain::Open) {
                continue;
            }
            // Full coverage is monotone under extra arms. A missing value is not.
            let exclusive = column.tests.len() == unguarded;
            let mut prefix = CoveragePrefix::new(&domain);
            // No ordered entry analysis runs for a projected field. An unsettled
            // constructor must not become a positive proof by enumerating its name.
            if let Some(rows) = domain.residual_refinement() {
                prefix.unclassified_entry = rows.heads.contains(&Possibility::Unclassified);
            }
            for (index, constructor, extent) in column.tests {
                prefix.observe_test(&domain, &arms[index], constructor, extent, false);
            }
            let verdict = match prefix.finish(&domain).coverage {
                Coverage::Exhaustive => FieldVerdict::Complete,
                Coverage::NonExhaustive if exclusive => FieldVerdict::Gap,
                Coverage::Unknown(TypecheckCapability::AnalyzeInhabitance) => {
                    missing_inhabitance = true;
                    continue;
                }
                _ => continue,
            };
            let (possible, used) = checker.match_type_possibility(tuple)?;
            return Ok(match possible {
                Possibility::Possible => TupleRefinement {
                    verdict: Some(verdict),
                    used_inhabitance: used || domain.uses_inhabitance(),
                },
                Possibility::Unclassified if !used => TupleRefinement {
                    verdict: Some(FieldVerdict::NeedsInhabitance),
                    ..Default::default()
                },
                _ => TupleRefinement::default(),
            });
        }
        Ok(TupleRefinement {
            verdict: missing_inhabitance.then_some(FieldVerdict::NeedsInhabitance),
            ..Default::default()
        })
    }
}
