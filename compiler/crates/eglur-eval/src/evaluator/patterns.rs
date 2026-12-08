use eglur_hir::{Body, PatternElement, PatternId, PatternKind, PatternPayload};

use super::{SupportReason, UnsupportedFeature};

fn split_trailing_rest(elements: &[PatternElement]) -> (&[PatternElement], bool) {
    match elements {
        [prefix @ .., PatternElement::Rest(_)] => (prefix, true),
        _ => (elements, false),
    }
}

pub(super) fn matching_prefix(
    elements: &[PatternElement],
    arity: usize,
) -> Option<&[PatternElement]> {
    let (prefix, has_rest) = split_trailing_rest(elements);
    let fits = if has_rest {
        prefix.len() <= arity
    } else {
        prefix.len() == arity
    };
    fits.then_some(prefix)
}

#[derive(Clone, Copy)]
pub(super) enum PatternUse {
    Binding,
    MatchArm,
}

impl PatternUse {
    pub(super) fn check(self, body: &Body, pattern: PatternId) -> Result<(), SupportReason> {
        let pattern = body.pattern(pattern).ok_or(SupportReason::Feature(
            UnsupportedFeature::InvalidCheckedProgram,
        ))?;
        match pattern.kind() {
            PatternKind::Binding(_)
            | PatternKind::Wildcard
            | PatternKind::Literal(_)
            | PatternKind::Unit
            | PatternKind::Variant {
                payload: PatternPayload::Absent,
                ..
            } => Ok(()),
            PatternKind::Alias { pattern, .. } | PatternKind::Group(pattern) => {
                self.check(body, *pattern)
            }
            PatternKind::Or(patterns) => patterns
                .iter()
                .try_for_each(|pattern| self.check(body, *pattern)),
            PatternKind::Tuple(elements)
            | PatternKind::Variant {
                payload: PatternPayload::Positional(elements),
                ..
            } => {
                let explicit = match self {
                    Self::Binding => elements.as_ref(),
                    Self::MatchArm => split_trailing_rest(elements).0,
                };
                for element in explicit {
                    let PatternElement::Pattern(pattern) = element else {
                        return Err(SupportReason::Feature(UnsupportedFeature::AdvancedPattern));
                    };
                    self.check(body, *pattern)?;
                }
                Ok(())
            }
            PatternKind::Struct { .. }
            | PatternKind::Variant {
                payload: PatternPayload::Named(_),
                ..
            } => Err(SupportReason::Feature(UnsupportedFeature::AdvancedPattern)),
            PatternKind::Invalid => Err(SupportReason::Feature(
                UnsupportedFeature::InvalidCheckedProgram,
            )),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use eglur_hir::{ExprKind, lower};
    use eglur_source::{FileId, SourceFile};
    use eglur_syntax::parse_validated;

    #[test]
    fn preflight_checks_explicit_children_and_allows_rest_only_in_match_arms() {
        let source = r#"
struct Record { field value: Bool }
enum Item { Plain
Named { value: Bool }
Pair(Record, Bool) }
fn pick(x: (Item, Bool)) -> Bool = match x {
  (Item::Plain, ..) => true,
  (Item::Named { value }, ..) => value,
  (Item::Pair(Record { value }, ..), _) => value,
  (_, _) => false
}
"#;
        let file = SourceFile::new(FileId::new(0), source.as_bytes().to_vec());
        let parsed = parse_validated(file.validate().unwrap());
        assert!(
            parsed.diagnostics().is_empty(),
            "{:?}",
            parsed.diagnostics()
        );
        let hir = lower(&parsed);
        assert!(hir.invalid_occurrences().is_empty());
        let (body, arms) = hir
            .bodies()
            .find_map(|(_, body)| {
                body.expressions().find_map(|(_, expr)| match expr.kind() {
                    ExprKind::Match(matched) => Some((body, &matched.arms)),
                    _ => None,
                })
            })
            .unwrap();
        let [rest, named, nested, exact] = arms.as_ref() else {
            panic!("expected four arms")
        };

        let advanced = Err(SupportReason::Feature(UnsupportedFeature::AdvancedPattern));
        assert_eq!(PatternUse::MatchArm.check(body, rest.pattern), Ok(()));
        assert_eq!(PatternUse::Binding.check(body, rest.pattern), advanced);
        assert_eq!(PatternUse::MatchArm.check(body, named.pattern), advanced);
        assert_eq!(PatternUse::MatchArm.check(body, nested.pattern), advanced);
        assert_eq!(PatternUse::Binding.check(body, exact.pattern), Ok(()));
    }
}
