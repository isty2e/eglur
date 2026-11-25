use super::session;
use eglur_driver::{CompileAttempt, ProgramMode, SupportProfile, TrustedCatalog};

const UNREACHABLE: &str = "MATCH_UNREACHABLE_ARM";

fn check(source: &str, expected: Option<(&str, &str)>) {
    let mut session = session(source);
    let catalog = TrustedCatalog::first_slice().unwrap();
    session
        .resolve_for(
            ProgramMode::Executable,
            &SupportProfile::semantic_core_v1(),
            Some(&catalog),
        )
        .unwrap();
    let attempt = CompileAttempt::finalize(session.seal(None).unwrap(), None).unwrap();
    let Some((code, last_site)) = expected else {
        assert!(
            matches!(attempt, CompileAttempt::Succeeded(_)),
            "{source}\n{}",
            attempt.render_human()
        );
        return;
    };
    let CompileAttempt::Rejected(rejected) = attempt else {
        panic!(
            "expected rejection, got {:?}: {source}",
            attempt.disposition()
        );
    };
    let [diagnostic] = rejected.errors().diagnostics() else {
        panic!("{source}\n{:?}", rejected.errors());
    };
    assert_eq!(diagnostic.code().as_str(), code, "{source}");
    let span = diagnostic
        .primary_span()
        .as_source()
        .unwrap()
        .file_span()
        .range();
    let site = &source[span.start().as_usize()..span.end().as_usize()];
    assert_eq!(site.trim(), last_site, "{source}");
    assert_eq!(
        span.start().as_usize() + site.len() - site.trim_start().len(),
        source.rfind(last_site).unwrap(),
        "{source}"
    );
}

fn program(ty: &str, value: &str, arms: &str) -> String {
    format!("fn main!() -> Unit {{ let x: {ty} = {value}\n_ = match x {{ {arms}, _ => 0 }} }}\n")
}

#[test]
fn rejects_the_later_arm_in_the_conformance_fixture() {
    let suite: serde_yaml::Value = serde_yaml::from_str(include_str!(
        "../../../../../tests/conformance/core/conditionals.yaml"
    ))
    .unwrap();
    let case = suite["tests"]
        .as_sequence()
        .unwrap()
        .iter()
        .find(|case| {
            case["id"].as_str() == Some("CFL-duplicate-literal-match-arm-is-compile-error")
        })
        .unwrap();
    check(case["code"].as_str().unwrap(), Some((UNREACHABLE, "1")));
}

#[test]
fn integer_coverage_uses_values_and_only_unguarded_predecessors() {
    for (ty, value, first, equal, other) in [
        ("u64", "10", "1_0", "10", "11"),
        ("Opt[i64]", "Some(10)", "Some(1_0)", "Some(10)", "Some(11)"),
        ("Res[i64, i64]", "Ok(10)", "Ok(1_0)", "Ok(10)", "Err(10)"),
    ] {
        for guard in ["", " if true"] {
            let arms = format!("{first} => 0, {other} => 0, {equal}{guard} => 0");
            check(&program(ty, value, &arms), Some((UNREACHABLE, equal)));
        }
        let arms =
            format!("{first} if true => 0, {equal} if false => 0, {other} => 0, {equal} => 0");
        check(&program(ty, value, &arms), None);
    }
}

#[test]
fn a_child_literal_does_not_stand_for_a_tuple_or_nested_constructor() {
    check(
        &program(
            "Opt[(i64, i64)]",
            "Some((1, 2))",
            "Some((1, 2)) => 0, Some((3, 2)) => 0",
        ),
        None,
    );
    check(
        &program(
            "Opt[Res[i64, i64]]",
            "Some(Ok(1))",
            "Some(Ok(1)) => 0, Some(Err(1)) => 0",
        ),
        None,
    );
    let source = format!(
        "enum Item {{ Pair(i64, i64) }}\n{}",
        program(
            "Item",
            "Item::Pair(1, 2)",
            "Item::Pair(1, 2) => 0, Item::Pair(1, 3) => 0, Item::Pair(1, ..) => 0, Item::Pair(2, 1) => 0"
        )
    );
    check(&source, None);
}

#[test]
fn grouping_and_binding_preserve_an_exact_payload_pattern() {
    let source = program(
        "Opt[i64]",
        "Some(10)",
        "v @ Some((1_0)) => 0, Some(10) => 0",
    );
    check(&source, Some((UNREACHABLE, "Some(10)")));
}

#[test]
fn invalid_literal_precedes_shadowed_arm_diagnostics() {
    check(
        &program("i8", "0", "1 => 0, 1 => 0, 128 => 0"),
        Some(("INT_OVERFLOW", "128")),
    );
}
