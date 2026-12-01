use super::pattern_checks::{attempt, check, pick};
use eglur_driver::CompileAttempt;

const UNREACHABLE: &str = "MATCH_UNREACHABLE_ARM";

#[test]
fn nested_option_coverage_requires_each_possible_constructor_path() {
    let source = |arms: &str| pick("Opt[Opt[i64]]", arms);
    check(
        &source("Some(None) => 1, Some(Some(v)) => v, None => 0"),
        None,
    );
    check(
        &source("None => 0, Some(Some(v)) => v, Some(None) => 1"),
        None,
    );
    for arms in [
        "None => 0, Some(None) => 1",
        "None => 0, Some(Some(v)) => v",
        "None => 0, Some(None) if true => 1, Some(Some(v)) => v",
        "None => 0, Some(None) => 1, Some(Some(v)) if flag => v",
    ] {
        let arms = arms.replacen("None =>", "first @ None =>", 1);
        check(
            &source(&arms),
            Some(("MATCH_NON_EXHAUSTIVE", "first @ None")),
        );
    }
    check(
        &source("Some(None) => 1, Some(Some(v)) => v, None => 0, _ => false"),
        Some((UNREACHABLE, "_")),
    );
    check(
        &source("Some(None) => 1, Some(None) if flag => false, _ => 0"),
        Some((UNREACHABLE, "Some(None)")),
    );
    check(&source("Some(None) => 1, _ => 0"), None);
    check(
        &source("Some(None) => 1, Some(None) if 123 => 2, _ => 0"),
        Some(("MATCH_GUARD_TYPE_MISMATCH", "123")),
    );
    check(
        &source("Some(None) => 1, Some(Some(_)) if 123 => 1, _ => 0"),
        Some(("MATCH_GUARD_TYPE_MISMATCH", "123")),
    );
}

#[test]
fn nested_option_coverage_keeps_literals_inside_the_inner_some() {
    let ty = "Opt[Opt[Bool]]";
    check(
        &pick(
            ty,
            "None => 0, Some(None) => 1, Some(Some(true)) => 2, Some(Some(false)) => 3",
        ),
        None,
    );
    check(
        &pick(
            ty,
            "Some(Some(true)) => 1, Some(Some(true)) => false, _ => 0",
        ),
        Some((UNREACHABLE, "Some(Some(true))")),
    );
    check(
        &pick(ty, "Some(Some(true)) => 1, Some(None) => false, _ => 0"),
        Some(("MATCH_ARM_TYPE_MISMATCH", "false")),
    );
    check(&pick("Opt[Opt[Never]]", "Some(None) => 1, None => 0"), None);
    check(
        &pick("Opt[Opt[Never]]", "Some(Some(_)) => false, _ => 0"),
        Some((UNREACHABLE, "Some(Some(_))")),
    );
}

#[test]
fn a_stopping_guard_removes_only_its_matched_path_from_ordered_results() {
    let source = |arms: &str| {
        format!(
            "fn test(n: i64) -> Bool = true\n{}",
            pick("Opt[Opt[i64]]", arms)
        )
    };
    check(
        &source("Some(Some(_)) if test({ return 7 }) => 1, Some(None) => 2, None => 3"),
        Some(("MATCH_NON_EXHAUSTIVE", "Some(Some(_))")),
    );
    check(
        &source(
            "Some(Some(_)) if test({ return 7 }) => 1, Some(None) => 2, Some(Some(_)) => false, None => 3",
        ),
        None,
    );
    check(
        &source(
            "None => 3, Some(Some(_)) if test({ return 7 }) => 1, Some(None) => false, Some(Some(_)) => 2",
        ),
        Some(("MATCH_ARM_TYPE_MISMATCH", "false")),
    );
    check(
        &source("Some(Some(_)) => 1, Some(None) => 2, Some(_) => false, None => 3"),
        Some((UNREACHABLE, "Some(_)")),
    );
    check(
        &source("Some(Some(_)) if flag => 1, Some(None) => 2, Some(_) => 4, None => 3"),
        None,
    );
}

#[test]
fn a_missing_leaf_path_requires_evidence_about_its_type() {
    let arms = "Some(None) => 1, None => 2";
    let generic =
        format!("fn f[T](x: Opt[Opt[T]]) -> i64 = match x {{ {arms} }}\nfn main!() -> Unit = ()\n");
    check(&generic, Some(("MATCH_NON_EXHAUSTIVE", "Some(None)")));
    let empty = format!("enum Empty {{}}\n{}", pick("Opt[Opt[Empty]]", arms));
    check(&empty, None);

    for variants in [
        "First(A[i64])\nSecond(A[Bool])",
        "Second(A[Bool])\nFirst(A[i64])",
    ] {
        let source = |arms: &str| {
            format!(
                "enum A[T] {{ Next(Box[A[i64]]) }}\nenum Root {{ {variants} }}\n{}",
                pick("Opt[Opt[Root]]", arms)
            )
        };
        let outcome = attempt(&source(arms));
        assert!(
            matches!(outcome, CompileAttempt::Unsupported(_)),
            "{}",
            outcome.render_human()
        );
        check(&source("Some(None) => 1, _ => 2"), None);
        check(
            &source("Some(None) => 1"),
            Some(("MATCH_NON_EXHAUSTIVE", "Some(None)")),
        );
    }
    let deeper = pick(
        "Opt[Opt[Opt[i64]]]",
        "Some(Some(Some(_))) => 0, Some(Some(None)) => 0, Some(None) => 1, None => 2",
    );
    assert!(matches!(attempt(&deeper), CompileAttempt::Unsupported(_)));
    for head in ["Some(Some(Some(_)))", "Some(Some(Some(..)))"] {
        let arms = format!("{head} => false, Some(Some(None)) => 0, Some(None) => 1, None => 2");
        check(
            &pick("Opt[Opt[Opt[Never]]]", &arms),
            Some((UNREACHABLE, head)),
        );
    }
}

#[test]
fn nested_coverage_demands_inhabitance_only_when_inspecting_the_inner_option() {
    use eglur_driver::{ProgramMode, SupportProfile, SupportProfileId, TrustedCatalog};
    use eglur_sema::{CompileCapability, TypecheckCapability};
    let full = SupportProfile::semantic_core_v1();
    let cap = CompileCapability::Typecheck(TypecheckCapability::AnalyzeInhabitance);
    let profile = SupportProfile::compile_only(
        full.schema(),
        SupportProfileId::new("option-without-inhabitance").unwrap(),
        full.compile_capabilities().filter(|c| *c != cap),
    )
    .unwrap();
    let catalog = TrustedCatalog::first_slice().unwrap();
    for (arms, needs_cap) in [
        ("None => 0, Some(_) => 1", false),
        ("Some(Some(_)) => false, Some(None) => 1, None => 0", true),
    ] {
        let mut session = super::session(&pick("Opt[Opt[Never]]", arms));
        let result = session
            .resolve_for(ProgramMode::Executable, &profile, Some(&catalog))
            .unwrap();
        assert_eq!(
            result
                .trace()
                .missing()
                .any(|entry| entry.capability() == cap),
            needs_cap,
            "{arms}"
        );
        let outcome = CompileAttempt::finalize(session.seal(None).unwrap(), None).unwrap();
        assert!(
            matches!(
                (needs_cap, &outcome),
                (false, CompileAttempt::Succeeded(_)) | (true, CompileAttempt::Unsupported(_))
            ),
            "{arms}: {}",
            outcome.render_human()
        );
    }
}
