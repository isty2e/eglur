use super::*;
use std::collections::{HashMap, HashSet};
use std::rc::Rc;

#[derive(Eq, Hash, PartialEq)]
enum RowPart<L> {
    Constructor(CanonicalTarget),
    Field(usize),
    EndField,
    Choice,
    Next,
    EndChoice,
    Literal(L),
}

#[derive(Eq, Hash, PartialEq)]
pub(in crate::body_types::checker) struct ProductRow(Box<[RowPart<PatternValue>]>);

impl ProductRow {
    // A whole constrained field may be absent in the earlier pattern. Never
    // skip a constructor or a literal inside a field that both patterns test.
    fn strictly_covers(&self, later: &Self) -> bool {
        if self.0.len() >= later.0.len() {
            return false;
        }
        let mut required = self.0.iter().peekable();
        let mut extra_depth = 0usize;
        for part in &later.0 {
            if extra_depth == 0 && required.next_if_eq(&part).is_some() {
                continue;
            }
            match part {
                RowPart::Field(_) => extra_depth += 1,
                RowPart::EndField if extra_depth != 0 => extra_depth -= 1,
                _ if extra_depth != 0 => {}
                _ => return false,
            }
        }
        required.next().is_none()
    }
}

#[derive(Default)]
pub(in crate::body_types::checker) struct ProductPatterns {
    unguarded: HashSet<Rc<ProductRow>>,
    // One witness per constructor keeps advisory work bounded by the later
    // pattern's size, even when a match contains many unrelated earlier arms.
    witnesses: HashMap<Option<CanonicalTarget>, (Rc<ProductRow>, PatternId)>,
    stopped: HashSet<Rc<ProductRow>>,
    guarded: Vec<Rc<ProductRow>>,
}

#[derive(Default)]
pub(in crate::body_types::checker) struct ProductOverlap {
    pub(in crate::body_types::checker) repeated: bool,
    pub(in crate::body_types::checker) stopped: bool,
    pub(in crate::body_types::checker) covered_by: Option<PatternId>,
}

impl ProductPatterns {
    pub(in crate::body_types::checker) fn begin_arm(&mut self) {
        self.guarded.clear();
    }

    pub(in crate::body_types::checker) fn observe(
        &mut self,
        row: Option<ProductRow>,
        head: Option<&CanonicalTarget>,
        arm: &eglur_hir::MatchArm,
    ) -> ProductOverlap {
        let Some(row) = row else {
            return ProductOverlap::default();
        };
        let repeated = self.unguarded.contains(&row);
        let stopped = self.stopped.contains(&row);
        let head = head.cloned();
        let covered_by = self
            .witnesses
            .get(&head)
            .and_then(|(earlier, pattern)| earlier.strictly_covers(&row).then_some(*pattern));

        if !repeated {
            let row = Rc::new(row);
            if arm.guard.is_none() {
                self.unguarded.insert(Rc::clone(&row));
                if !stopped && covered_by.is_none() {
                    self.witnesses.insert(head, (row, arm.pattern));
                }
            } else if !stopped {
                self.guarded.push(row);
            }
        }
        ProductOverlap {
            repeated,
            stopped,
            covered_by,
        }
    }

    pub(in crate::body_types::checker) fn stop_guard(&mut self) {
        self.stopped.extend(self.guarded.drain(..));
    }
}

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
                    | PatternContinuation::Choice(_)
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

    pub(super) fn begin_choice(&mut self) -> usize {
        let Some(parts) = &mut self.0 else { return 0 };
        let start = parts.len();
        parts.push(RowPart::Choice);
        start
    }

    pub(super) fn next_alternative(&mut self) {
        if let Some(parts) = &mut self.0 {
            parts.push(RowPart::Next);
        }
    }

    pub(super) fn end_choice(
        &mut self,
        start: usize,
        field: &PatternCheck<ValidatedLiteral<'hir>>,
    ) {
        let Some(parts) = &mut self.0 else { return };
        if field.is_irrefutable() && field.projection == ProjectionProof::Structural {
            parts.truncate(start);
        } else if let PatternExtent::Literal(literal) = field.extent {
            parts.truncate(start);
            parts.push(RowPart::Literal(literal));
        } else {
            parts.push(RowPart::EndChoice);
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
        if parts.is_empty()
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
                RowPart::Choice => RowPart::Choice,
                RowPart::Next => RowPart::Next,
                RowPart::EndChoice => RowPart::EndChoice,
                RowPart::Literal(lit) => RowPart::Literal(lit.value.for_search(strings, file)?),
            });
        }
        Ok(Some(ProductRow(row.into_boxed_slice())))
    }
}
