use super::{diagnostic_codes, ownership_profile, session};
use eglur_driver::{ProgramMode, SealedCompilation, SupportProfile, TrustedCatalog};
use eglur_sema::DeclarationKind;

fn compile_library(source: &str, profile: &SupportProfile) -> SealedCompilation {
    let catalog = TrustedCatalog::first_slice().unwrap();
    let mut session = session(source);
    session
        .resolve_for(ProgramMode::Library, profile, Some(&catalog))
        .unwrap();
    session.seal(None).unwrap()
}

#[test]
fn tuple_ownership_is_rejected_at_formation_before_any_projection() {
    let profile = SupportProfile::semantic_core_v1();
    for (source, offending) in [
        ("fn f(x: Own[i64]) -> Own[i64] = (move x, 1).0", "move x"),
        ("fn f(x: Own[i64]) -> i64 = (x, 1).1", "x"),
        ("fn f(r: &Own[i64]) -> Own[i64] = (*r, 1).0", "*r"),
        ("fn f(x: Own[i64]) -> i64 = (1, (2, &x)).0", "&x"),
        ("fn f(x: Opt[Own[i64]]) -> i64 = (1, move x).0", "move x"),
        (
            "fn f(x: Own[i64]) -> Own[i64] {\nlet t = (move x, 1)\nlet p = &t\n\
             let y = (*p).0\nlet (orig, _) = t\ndrop_own move orig\nreturn move y\n}",
            "move x",
        ),
        (
            "fn f(x: Own[i64]) -> Own[i64] {\nlet t: (Own[i64], i64) = (move x, 1)\nreturn t.0\n}",
            "Own[i64]",
        ),
    ] {
        let sealed = compile_library(source, &profile);
        assert!(!sealed.trace().has_unsupported(), "{source}");
        assert_eq!(
            diagnostic_codes(sealed.diagnostics()),
            ["OWNERSHIP_TYPE_POSITION_FORBIDDEN"],
            "{source}"
        );
        assert!(sealed.checked_program().is_none(), "{source}");
        let diagnostic = &sealed.diagnostics().diagnostics()[0];
        let span = diagnostic
            .primary_span()
            .as_source()
            .unwrap()
            .file_span()
            .range();
        assert_eq!(
            source[span.start().as_usize()..span.end().as_usize()].trim(),
            offending
        );
    }
}

#[test]
fn tuple_ownership_keeps_unrelated_missing_inputs() {
    let profile = ownership_profile();
    for elements in ["[1], move x", "move x, [1]"] {
        let source = format!("fn f(x: Own[i64]) -> Unit {{ let t = ({elements}) }}");
        let sealed = compile_library(&source, &profile);
        assert!(
            sealed
                .trace()
                .missing()
                .any(|entry| entry.capability().stable_key() == "typecheck.containers")
        );
        assert_eq!(
            diagnostic_codes(sealed.diagnostics()),
            ["OWNERSHIP_TYPE_POSITION_FORBIDDEN"],
            "{source}"
        );
        assert!(sealed.checked_program().is_none());
    }
}

#[test]
fn tuple_restriction_preserves_local_references_and_desugared_calls() {
    let sealed = compile_library(
        "fn f(r: &i64) -> i64 = (*r, 1).0\n\
         fn g(x: i64) -> i64 {\nlet t = (&x, 1)\nreturn *(t.0)\n}\n\
         fn take(x: Own[i64], n: i64) -> i64 {\ndrop_own move x\nreturn n\n}\n\
         fn h(x: Own[i64]) -> i64 = (move x, 1).apply(take)",
        &SupportProfile::semantic_core_v1(),
    );
    assert!(
        sealed.checked_program().is_some(),
        "{:?}",
        sealed.diagnostics()
    );
}

fn assert_codes(source: &str, expected: &[&str]) {
    let catalog = TrustedCatalog::first_slice().unwrap();
    let mut session = session(source);
    let analysis = session
        .resolve(&SupportProfile::semantic_core_v1(), Some(&catalog))
        .unwrap();
    assert!(
        analysis.trace().missing().next().is_none(),
        "{source}\n{:?}",
        analysis.trace().missing().collect::<Vec<_>>()
    );
    let resolution = analysis.resolution().unwrap();
    let eglur_sema::PhaseProduct::Performed(facts) = resolution.ownership_facts() else {
        panic!("ownership checking was not performed");
    };
    for declaration in resolution
        .declarations()
        .modules()
        .flat_map(eglur_sema::ModuleDeclarations::declarations)
        .filter(|declaration| declaration.kind() == DeclarationKind::Function)
    {
        assert!(
            matches!(facts.body(declaration.id()), eglur_sema::FactState::Known(summary) if summary.status() == eglur_sema::OwnershipBodyStatus::Checked)
        );
    }
    let snapshot = session.into_diagnostics(None);
    assert_eq!(
        diagnostic_codes(&snapshot),
        expected,
        "{source}\n{snapshot:?}"
    );
}

fn source(width: usize, consumed: usize, selected: usize, receiver: &str, setup: &str) -> String {
    let parameters = (0..width)
        .map(|index| format!("v{index}: i64"))
        .collect::<Vec<_>>()
        .join(", ");
    format!(
        "fn peek(_view: &i64) -> i64 = 0\n\
         fn inspect({parameters}) -> i64 {{\n\
         {setup}\nlet root = own v{consumed}\n\
         let n = peek({receiver}.{selected})\n\
         drop_own move root\nreturn n\n}}\n"
    )
}

#[test]
fn alternatives_share_reference_origins_only_at_the_same_projection() {
    let source = |pattern: &str, consumed: &str| {
        format!(
            "fn peek(_v: &i64) -> i64 = 0\n\
         fn f(a: i64, b: i64) -> i64 {{\nlet input = (&a, &b)\n\
         return match input {{ {pattern} => {{ let h = own {consumed}\n\
         let n = peek(v)\ndrop_own move h\nyield n }} }}\n}}"
        )
    };
    for pattern in ["(v | v, _)", "(v, _) | (v, _)"] {
        assert_codes(&source(pattern, "a"), &["OWNERSHIP_USE_AFTER_DISCHARGE"]);
        assert_codes(&source(pattern, "b"), &[]);
    }
    super::ordered_guards::incomplete(&source("(v, _) | (_, v)", "a"));
}

#[test]
fn named_tuple_projection_checks_only_the_selected_root() {
    for width in [2, 8] {
        let references = (0..width)
            .map(|index| format!("&v{index}"))
            .collect::<Vec<_>>()
            .join(", ");
        let setup = format!("let pair = ({references},)");
        for consumed in [0, width - 1] {
            for selected in 0..width {
                for receiver in ["pair", "(pair)"] {
                    let expected: &[&str] = if selected == consumed {
                        &["OWNERSHIP_USE_AFTER_DISCHARGE"]
                    } else {
                        &[]
                    };
                    assert_codes(
                        &source(width, consumed, selected, receiver, &setup),
                        expected,
                    );
                }
            }
        }
    }
}

#[test]
fn computed_receivers_still_check_unselected_written_borrows() {
    for width in [2, 8] {
        let references = (0..width)
            .map(|index| format!("&v{index}"))
            .collect::<Vec<_>>()
            .join(", ");
        let receiver = format!("({references},)");
        for consumed in [0, width - 1] {
            for selected in [0, width - 1] {
                assert_codes(
                    &source(width, consumed, selected, &receiver, ""),
                    &["OWNERSHIP_USE_AFTER_DISCHARGE"],
                );
            }
        }
    }
}

#[test]
fn reassigned_aliases_are_read_at_their_projection() {
    assert_codes(
        concat!(
            "fn peek(_view: &i64) -> i64 = 0\n",
            "fn inspect(value: i64, other: i64) -> i64 {\n",
            "  let mut pair = (&value, &other)\n",
            "  pair = (&other, &other)\n",
            "  let root = own value\n",
            "  let n = peek(pair.0)\n",
            "  drop_own move root\n",
            "  return n\n",
            "}\n",
        ),
        &[],
    );
}

#[test]
fn nested_unselected_components_do_not_pollute_selected_roots() {
    assert_codes(
        concat!(
            "fn peek(_view: &i64) -> i64 = 0\n",
            "fn inspect(first: i64, second: i64, third: i64) -> i64 {\n",
            "  let inner = (&first, &second)\n",
            "  let outer = (inner, &third)\n",
            "  let root = own first\n",
            "  let n = peek(outer.1)\n",
            "  drop_own move root\n",
            "  return n\n",
            "}\n",
        ),
        &[],
    );
}
