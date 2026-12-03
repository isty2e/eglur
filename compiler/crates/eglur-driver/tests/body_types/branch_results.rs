use super::session;
use eglur_diagnostics::{Diagnostic, DiagnosticDataValue, DiagnosticSnapshot};
use eglur_driver::{CompileAttempt, ProgramMode, RejectedAttempt, SupportProfile, TrustedCatalog};
use eglur_sema::{CompileCapability, TypecheckCapability};

const MATCH: &str = "MATCH_ARM_TYPE_MISMATCH";
const IF: &str = "IF_BRANCH_TYPE_MISMATCH";

fn program(declarations: &str) -> String {
    format!("fn n() -> i64 = 2\n{declarations}\nfn main!() -> Unit = ()\n")
}

fn compile(source: &str) -> CompileAttempt {
    let mut session = session(source);
    session
        .resolve_for(
            ProgramMode::Executable,
            &SupportProfile::semantic_core_v1(),
            Some(&TrustedCatalog::first_slice().unwrap()),
        )
        .unwrap();
    CompileAttempt::finalize(session.seal(None).unwrap(), None).unwrap()
}

fn reject(source: &str) -> RejectedAttempt {
    let CompileAttempt::Rejected(rejected) = compile(source) else {
        panic!("expected rejection")
    };
    rejected
}

fn site<'a>(source: &'a str, diagnostic: &Diagnostic) -> &'a str {
    let span = diagnostic
        .primary_span()
        .as_source()
        .unwrap()
        .file_span()
        .range();
    source[span.start().as_usize()..span.end().as_usize()].trim()
}

fn assert_join(source: &str, d: &Diagnostic, code: &str, at: &str, left: &str, right: &str) {
    assert_eq!((d.code().as_str(), site(source, d)), (code, at));
    assert_eq!(d.data()["left_type"], DiagnosticDataValue::from(left));
    assert_eq!(d.data()["right_type"], DiagnosticDataValue::from(right));
}

#[test]
fn match_reports_the_first_incompatible_normal_arm() {
    let source = program(
        "fn choose(x: Opt[i64]) -> Bool = match x { None => false, Some(0) => n(), Some(_) => \"end\" }",
    );
    let rejected = reject(&source);
    let [first] = rejected.errors().diagnostics() else {
        panic!("{:?}", rejected.errors())
    };
    assert_join(&source, first, MATCH, "n()", "Bool", "i64");
}

#[test]
fn three_way_if_reports_one_result_mismatch_at_the_if() {
    let expression = "if x { yield false } else { yield n() } unknown { yield \"end\" }";
    let source = program(&format!("fn choose(x: Tri) -> Bool = {expression}"));
    let rejected = reject(&source);
    let mut joins = rejected
        .errors()
        .diagnostics()
        .iter()
        .filter(|d| d.code().as_str() == IF);
    assert_join(
        &source,
        joins.next().unwrap(),
        IF,
        expression,
        "Bool",
        "i64",
    );
    assert!(joins.next().is_none());
}

#[test]
fn later_written_errors_and_nested_joins_survive_an_outer_mismatch() {
    let source = program(
        "fn choose(x: Opt[i64]) -> Bool = match x {\n\
          None => false, Some(0) => n(), Some(1) => n().0,\n\
          Some(_) => match x { None => n(), Some(0) => true, Some(_) => \"inner\" } }",
    );
    let rejected = reject(&source);
    let [outer, projection, inner] = rejected.errors().diagnostics() else {
        panic!("{:?}", rejected.errors())
    };
    assert_join(&source, outer, MATCH, "n()", "Bool", "i64");
    assert_eq!(
        (projection.code().as_str(), site(&source, projection)),
        ("TUPLE_PROJECTION_NON_TUPLE", "n().0")
    );
    assert_join(&source, inner, MATCH, "true", "i64", "Bool");
}

#[test]
fn join_uses_the_accumulated_type_and_skips_exiting_arms() {
    let source = program(
        "fn choose!(x: Opt[i64], a: &mut i64, b: &i64) -> Bool = match x {\n\
          None => { return true }, Some(0) => a, Some(1) => b, Some(2) => false, Some(_) => \"end\" }",
    );
    let rejected = reject(&source);
    let [first] = rejected.errors().diagnostics() else {
        panic!("{:?}", rejected.errors())
    };
    assert_join(&source, first, MATCH, "false", "&i64", "Bool");
}

#[test]
fn conditional_widening_must_settle_before_reporting_the_left_type() {
    let source = |arms: &str| {
        program(&format!(
            "enum A[T] {{ Next(Box[A[i64]]) }}\nenum Root {{ First(A[i64])\nSecond(A[Bool]) }}\n\
             fn choose!(x: Res[Root, i64], a: &mut i64, b: &i64) -> Bool = match x {{ {arms} }}"
        ))
    };
    let unsettled = source("Err(0) => a, Ok(_) => b, Err(_) => false");
    let CompileAttempt::Unsupported(attempt) = compile(&unsettled) else {
        panic!("the first failed join has two possible left types");
    };
    assert!(attempt.diagnostics().diagnostics().is_empty());

    let settled = source("Err(0) => a, Ok(_) => b, Err(1) => b, Err(_) => false");
    let rejected = reject(&settled);
    let [diagnostic] = rejected.errors().diagnostics() else {
        panic!("{:?}", rejected.errors());
    };
    assert_join(&settled, diagnostic, MATCH, "false", "&i64", "Bool");
}

#[test]
fn an_unsettled_arm_context_does_not_choose_an_integer_width() {
    for expression in ["256", "{ yield (256) }", "256 + 0"] {
        let compile_with = |root: &str| {
            compile(&program(&format!(
                "{root}\nfn choose(x: Res[Root, i64], wide: i64) -> u8 = match x {{ \
                 Ok(_) => wide, Err(_) => {expression}, Err(0) => 3 }}"
            )))
        };
        let result = compile_with(
            "enum A[T] { Next(Box[A[i64]]) }\nenum Root { First(A[i64])\nSecond(A[Bool]) }",
        );
        let CompileAttempt::Unsupported(attempt) = &result else {
            panic!("{expression}: {}", result.render_human());
        };
        assert!(
            attempt.diagnostics().diagnostics().is_empty(),
            "{}",
            result.render_human()
        );

        for (root, code) in [
            ("enum Root { Loop(Box[Root]) }", "INT_OVERFLOW"),
            ("enum Root { Live }", "MATCH_UNREACHABLE_ARM"),
        ] {
            let result = compile_with(root);
            let CompileAttempt::Rejected(rejected) = &result else {
                panic!("{expression}: {}", result.render_human());
            };
            assert_eq!(rejected.errors().diagnostics()[0].code().as_str(), code);
        }
    }
}

#[test]
fn missing_branch_input_does_not_supply_a_type_or_hide_an_independent_join() {
    let source = program(
        "fn choose(x: Opt[i64]) -> Bool = match x { None => [true], Some(0) => false, Some(1) => n(), Some(_) => \"end\" }",
    );
    let CompileAttempt::Unsupported(attempt) = compile(&source) else {
        panic!("expected incomplete analysis")
    };
    assert!(attempt.trace().trace().missing().any(|entry| {
        entry.capability() == CompileCapability::Typecheck(TypecheckCapability::CheckContainers)
    }));
    let DiagnosticSnapshot::Rejected(rejected) = attempt.diagnostics() else {
        panic!("expected the independent mismatch")
    };
    let [first] = rejected.diagnostics() else {
        panic!("{rejected:?}")
    };
    assert_join(&source, first, MATCH, "n()", "Bool", "i64");
}

#[test]
fn later_literals_keep_the_context_from_before_the_failed_join() {
    let conditional = "if x { yield narrow } else { yield false } unknown { yield 256 }";
    for (arg, expression, code, blame) in [
        (
            "Opt[i64]",
            "match x { None => narrow, Some(0) => false, Some(_) => 256 }",
            MATCH,
            "false",
        ),
        ("Tri", conditional, IF, conditional),
    ] {
        let source = program(&format!(
            "fn choose(x: {arg}, narrow: u8) -> i64 = {expression}"
        ));
        let rejected = reject(&source);
        let errors = rejected.errors().diagnostics();
        let join = errors.iter().find(|d| d.code().as_str() == code).unwrap();
        assert_join(&source, join, code, blame, "u8", "Bool");

        let overflow = errors
            .iter()
            .find(|d| d.code().as_str() == "INT_OVERFLOW")
            .unwrap_or_else(|| panic!("{errors:?}"));
        assert_eq!(site(&source, overflow), "256");
    }
}
