use super::*;

#[derive(Default)]
pub(in super::super) enum TupleRefinement {
    #[default]
    Unknown,
    Projection(ProjectionProof),
    Gap(ProjectionProof),
}

impl TupleRefinement {
    fn totality(self) -> Option<ProjectionProof> {
        match self {
            Self::Projection(proof) => Some(proof),
            Self::Gap(_) | Self::Unknown => None,
        }
    }

    pub(in super::super) fn used_inhabitance(&self) -> bool {
        matches!(
            self,
            Self::Projection(ProjectionProof::Inhabitance)
                | Self::Gap(ProjectionProof::Inhabitance)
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
            Self::Projection(ProjectionProof::MissingInhabitance)
            | Self::Gap(ProjectionProof::MissingInhabitance) => {
                Coverage::Unknown(TypecheckCapability::AnalyzeInhabitance)
            }
            Self::Projection(_) => Coverage::Exhaustive,
            Self::Gap(_) => Coverage::NonExhaustive,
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

type FieldTest<T> = (ProjectionProof, Option<T>, PatternExtent<LiteralHead>);

impl MatchDomain {
    pub(in super::super::super) fn field_totality<'a>(
        &self,
        tests: impl Iterator<Item = FieldTest<&'a CanonicalTarget>> + Clone,
    ) -> Option<ProjectionProof> {
        self.field_coverage(tests).totality()
    }

    fn field_coverage<'a>(
        &self,
        tests: impl Iterator<Item = FieldTest<&'a CanonicalTarget>> + Clone,
    ) -> TupleRefinement {
        use ProjectionProof::*;
        let mut prefix = CoveragePrefix::new(self);
        // Projected tests lack ordered entry analysis. An unsettled
        // constructor must not prove coverage just by naming it.
        if let Some(rows) = self.residual_refinement() {
            prefix.unclassified_entry = rows.heads.contains(&Possibility::Unclassified);
        }
        // A missing premise matters only if its tests can close the column.
        // Check direct evidence first, independent of the written order.
        let mut proof = if self.uses_inhabitance() {
            Inhabitance
        } else {
            Complete
        };
        for level in [Complete, Inhabitance, MissingInhabitance] {
            let mut pending = false;
            for (dependency, constructor, extent) in tests.clone() {
                pending |= dependency > level;
                if dependency.max(Complete) == level {
                    proof = proof.max(level);
                    prefix.observe_test(self, constructor, extent, false);
                    if prefix.total {
                        break;
                    }
                }
            }
            if prefix.total || !pending {
                break;
            }
        }
        match prefix.finish(self).coverage {
            Coverage::Exhaustive => TupleRefinement::Projection(proof),
            Coverage::NonExhaustive => TupleRefinement::Gap(proof),
            Coverage::Unknown(TypecheckCapability::AnalyzeInhabitance) => {
                TupleRefinement::Projection(MissingInhabitance)
            }
            _ => TupleRefinement::Unknown,
        }
    }
}

struct Column {
    ty: TypeId,
    rows: usize,
    tests: Vec<FieldTest<CanonicalTarget>>,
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
                proof,
            } => {
                let column = self.columns.entry(slot).or_insert_with(|| Column {
                    ty,
                    rows: 0,
                    tests: Vec::new(),
                });
                column.rows += 1;
                column.tests.extend(
                    std::iter::once(first)
                        .chain(rest)
                        .map(|(head, extent)| (proof, head, extent)),
                );
            }
            ProjectedRow::Other => {}
        }
    }

    pub(super) fn guard_totality(
        self,
        checker: &mut BodyChecker<'_, '_, '_>,
    ) -> Result<Option<ProjectionProof>, BodyFlow> {
        Ok(self.analyze(checker)?.totality())
    }

    pub(super) fn resolve(
        self,
        checker: &mut BodyChecker<'_, '_, '_>,
        tuple: TypeId,
    ) -> Result<TupleRefinement, BodyFlow> {
        let verdict = self.analyze(checker)?;
        // A complete column covers even an empty product. Only a gap needs
        // a witness for the other fields.
        let TupleRefinement::Gap(proof) = verdict else {
            return Ok(verdict);
        };
        Ok(match checker.match_type_possibility(tuple)? {
            (Possibility::Possible, true) => {
                TupleRefinement::Gap(proof.max(ProjectionProof::Inhabitance))
            }
            (Possibility::Possible, false) => verdict,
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
            let tests = column.tests.iter().map(|(p, h, e)| (*p, h.as_ref(), *e));
            match domain.field_coverage(tests) {
                TupleRefinement::Projection(proof) => {
                    best = Some(best.map_or(proof, |p| p.min(proof)))
                }
                // Full coverage is monotone under extra rows. A missing value is not.
                gap @ TupleRefinement::Gap(_) if column.rows == self.rows && best.is_none() => {
                    return Ok(gap);
                }
                _ => {}
            }
        }
        Ok(best.map_or(TupleRefinement::Unknown, TupleRefinement::Projection))
    }
}
