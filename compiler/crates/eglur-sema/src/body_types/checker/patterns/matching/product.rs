use super::*;

#[derive(Eq, Hash, PartialEq)]
enum RowPart<L> {
    Constructor(CanonicalTarget),
    Field(usize),
    EndField,
    Literal(L),
}

#[derive(Eq, Hash, PartialEq)]
pub(in crate::body_types::checker) struct ProductRow(Box<[RowPart<PatternValue>]>);

/// The validation walk emits a flat row of tests. Fields with no tests (including
/// bindings and omitted rest fields) impose no constraint and leave no trace.
pub(super) struct ProductRowCapture<'hir>(Option<Vec<RowPart<ValidatedLiteral<'hir>>>>);

impl<'hir> ProductRowCapture<'hir> {
    pub(super) fn new(enabled: bool) -> Self {
        Self(enabled.then(Vec::new))
    }

    pub(super) fn visit(&mut self, plan: &PatternPlan<'hir>) {
        let Some(parts) = &mut self.0 else { return };
        match plan {
            PatternPlan::Complete(Outcome::Known(check)) => {
                if let Some(target) = &check.constructor {
                    parts.push(RowPart::Constructor(target.clone()));
                }
                match check.extent {
                    PatternExtent::All => {}
                    PatternExtent::Literal(lit) => parts.push(RowPart::Literal(lit)),
                    PatternExtent::Partial | PatternExtent::WithKnownMiss => self.0 = None,
                }
            }
            PatternPlan::Child {
                continuation:
                    PatternContinuation::UnaryVariant(target)
                    | PatternContinuation::Variant {
                        declaration: target,
                        ..
                    },
                ..
            } => {
                parts.push(RowPart::Constructor(target.clone()));
            }
            PatternPlan::Child {
                continuation:
                    PatternContinuation::Alias { .. }
                    | PatternContinuation::Group
                    | PatternContinuation::Tuple { .. },
                ..
            } => {}
            PatternPlan::Complete(_) => self.0 = None,
        }
    }

    pub(super) fn enter_field(&mut self, slot: usize) {
        if let Some(parts) = &mut self.0 {
            parts.push(RowPart::Field(slot));
        }
    }

    pub(super) fn leave_field(&mut self) {
        let Some(parts) = &mut self.0 else { return };
        if matches!(parts.last(), Some(RowPart::Field(_))) {
            parts.pop();
        } else {
            parts.push(RowPart::EndField);
        }
    }

    pub(super) fn finish(
        self,
        check: &PatternCheck<ValidatedLiteral<'hir>>,
        strings: &mut MatchStrings,
        file: FileId,
    ) -> Result<Option<ProductRow>, BodyTypingError> {
        let Some(parts) = self.0 else { return Ok(None) };
        if check.constructor.is_none()
            || matches!(check.extent, PatternExtent::All | PatternExtent::Literal(_))
        {
            return Ok(None);
        }
        let mut row = Vec::with_capacity(parts.len());
        for part in parts {
            row.push(match part {
                RowPart::Constructor(target) => RowPart::Constructor(target),
                RowPart::Field(slot) => RowPart::Field(slot),
                RowPart::EndField => RowPart::EndField,
                RowPart::Literal(lit) => {
                    let Some(value) = lit.value(strings, file)? else {
                        return Ok(None);
                    };
                    RowPart::Literal(value)
                }
            });
        }
        Ok(Some(ProductRow(row.into_boxed_slice())))
    }
}
