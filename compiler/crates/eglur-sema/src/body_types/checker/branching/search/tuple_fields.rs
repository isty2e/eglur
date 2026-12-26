use super::*;

#[derive(Default)]
pub(in super::super) enum TupleRefinement {
    #[default]
    Unknown,
    Projection(ProjectionProof),
    Gap {
        used_inhabitance: bool,
    },
}

impl TupleRefinement {
    pub(in super::super) fn used_inhabitance(&self) -> bool {
        matches!(
            self,
            Self::Projection(ProjectionProof::Inhabitance)
                | Self::Gap {
                    used_inhabitance: true
                }
        )
    }

    pub(super) fn apply(self, outer: Coverage) -> Coverage {
        if !matches!(
            outer,
            Coverage::Unknown(TypecheckCapability::AnalyzePatternCoverage)
        ) {
            return outer;
        }
        match self {
            Self::Projection(ProjectionProof::MissingInhabitance) => {
                Coverage::Unknown(TypecheckCapability::AnalyzeInhabitance)
            }
            Self::Projection(_) => Coverage::Exhaustive,
            Self::Gap { .. } => Coverage::NonExhaustive,
            Self::Unknown => outer,
        }
    }
}

#[derive(Default)]
pub(super) struct TupleColumns {
    columns: BTreeMap<usize, Column>,
    proof: Option<ProjectionProof>,
    rows: usize,
}

type FieldTest = (Option<CanonicalTarget>, PatternExtent<LiteralHead>);

struct Column {
    ty: TypeId,
    rows: usize,
    direct: Vec<FieldTest>,
    analyzed: Vec<FieldTest>,
}

impl TupleColumns {
    pub(super) fn record(&mut self, row: patterns::ProjectedRow) {
        use patterns::ProjectedRow;
        if matches!(
            self.proof,
            Some(ProjectionProof::Structural | ProjectionProof::Complete)
        ) {
            return;
        }
        self.rows += 1;
        match row {
            ProjectedRow::Proof(proof) => {
                self.proof = Some(self.proof.map_or(proof, |p| p.min(proof)))
            }
            ProjectedRow::Column {
                slot,
                ty,
                first,
                rest,
                used_inhabitance,
            } => {
                let column = self.columns.entry(slot).or_insert_with(|| Column {
                    ty,
                    rows: 0,
                    direct: Vec::new(),
                    analyzed: Vec::new(),
                });
                column.rows += 1;
                let tests = if used_inhabitance {
                    &mut column.analyzed
                } else {
                    &mut column.direct
                };
                tests.push(first);
                tests.extend(rest);
            }
            ProjectedRow::Other => {}
        }
    }

    pub(super) fn guard_totality(
        self,
        checker: &mut BodyChecker<'_, '_, '_>,
    ) -> Result<Option<ProjectionProof>, BodyFlow> {
        Ok(match self.analyze(checker)? {
            TupleRefinement::Projection(proof) => Some(proof),
            _ => None,
        })
    }

    pub(super) fn resolve(
        self,
        checker: &mut BodyChecker<'_, '_, '_>,
        tuple: TypeId,
    ) -> Result<TupleRefinement, BodyFlow> {
        let verdict = self.analyze(checker)?;
        // A complete column covers even an empty product. Only a gap needs
        // a witness for the other fields.
        let TupleRefinement::Gap { used_inhabitance } = verdict else {
            return Ok(verdict);
        };
        Ok(match checker.match_type_possibility(tuple)? {
            (Possibility::Possible, used) => TupleRefinement::Gap {
                used_inhabitance: used || used_inhabitance,
            },
            (Possibility::Unclassified, false) => {
                TupleRefinement::Projection(ProjectionProof::MissingInhabitance)
            }
            _ => TupleRefinement::Unknown,
        })
    }

    fn analyze(self, checker: &mut BodyChecker<'_, '_, '_>) -> Result<TupleRefinement, BodyFlow> {
        use ProjectionProof::*;
        let mut best = self.proof;
        for column in self.columns.into_values() {
            if matches!(best, Some(Structural | Complete)) {
                break;
            }
            let Some(domain) = checker.tuple_field_domain(column.ty)? else {
                best.get_or_insert(MissingInhabitance);
                continue;
            };
            if matches!(domain, MatchDomain::Open) {
                continue;
            }
            let mut prefix = CoveragePrefix::new(&domain);
            // Projected tests lack ordered entry analysis. An unsettled
            // constructor must not prove coverage just by naming it.
            if let Some(rows) = domain.residual_refinement() {
                prefix.unclassified_entry = rows.heads.contains(&Possibility::Unclassified);
            }
            // A redundant test must not add a dependency to a direct proof.
            for (constructor, extent) in column.direct {
                prefix.observe_test(&domain, constructor, extent, false);
            }
            let mut used = domain.uses_inhabitance();
            if !prefix.total {
                used |= !column.analyzed.is_empty();
                for (constructor, extent) in column.analyzed {
                    prefix.observe_test(&domain, constructor, extent, false);
                }
            }
            match prefix.finish(&domain).coverage {
                Coverage::Exhaustive => best = Some(if used { Inhabitance } else { Complete }),
                // Full coverage is monotone under extra rows. A missing value is not.
                Coverage::NonExhaustive if column.rows == self.rows && best.is_none() => {
                    return Ok(TupleRefinement::Gap {
                        used_inhabitance: used,
                    });
                }
                Coverage::Unknown(TypecheckCapability::AnalyzeInhabitance) => {
                    best.get_or_insert(MissingInhabitance);
                }
                _ => {}
            }
        }
        Ok(best.map_or(TupleRefinement::Unknown, TupleRefinement::Projection))
    }
}
