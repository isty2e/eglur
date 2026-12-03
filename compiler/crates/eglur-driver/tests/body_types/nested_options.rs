use super::pattern_checks::{attempt, check, pick};
use eglur_driver::CompileAttempt;

const UNREACHABLE: &str = "MATCH_UNREACHABLE_ARM";

#[test]
fn tuple_payloads_distinguish_reachable_missing_and_impossible_paths() {
    let ty = "Opt[Opt[(i64, i64)]]";
    for arms in [
        "Some(Some(p)) => 1, _ => 0",
        "None => 0, Some(Some(p)) => 1, _ => 2",
        "Some(None) => 1, Some(p) => 2, None => 0",
    ] {
        check(&pick(ty, arms), None);
    }
    let missing = "Some(None) => 1, None => 0";
    check(
        &pick(ty, missing),
        Some(("MATCH_NON_EXHAUSTIVE", "Some(None)")),
    );
    let empty = "Opt[Opt[(Never, i64)]]";
    check(&pick(empty, missing), None);
    check(
        &pick(empty, "Some(Some(_)) => false, _ => 0"),
        Some((UNREACHABLE, "Some(Some(_))")),
    );
}

#[test]
fn transparent_payloads_and_stored_fields_follow_their_value_domains() {
    let declarations = "struct Point { field n: i64 }\nstruct Cell[T] { field value: Box[T] }\n";
    let missing = "Some(None) => 1, None => 0";
    for ty in [
        "Point",
        "Cell[i64]",
        "Box[i64]",
        "Seq[Never]",
        "Res[Never, i64]",
    ] {
        let source = |arms| format!("{declarations}{}", pick(&format!("Opt[Opt[{ty}]]"), arms));
        check(&source("Some(Some(_)) => 1, _ => 0"), None);
        check(
            &source(missing),
            Some(("MATCH_NON_EXHAUSTIVE", "Some(None)")),
        );
    }
    for ty in ["Cell[Never]", "Box[Never]", "Res[Never, Never]"] {
        let source = |arms| format!("{declarations}{}", pick(&format!("Opt[Opt[{ty}]]"), arms));
        check(&source(missing), None);
        check(
            &source("Some(Some(_)) => false, _ => 0"),
            Some((UNREACHABLE, "Some(Some(_))")),
        );
    }
}

#[test]
fn a_leaf_constructor_can_leave_inputs_for_a_nested_fallback() {
    for (decl, ty, head, value) in [
        ("", "Opt[i64]", "Some(n)", "n"),
        ("", "Opt[i64]", "None", "3"),
        ("enum E { A(i64)\nB }\n", "E", "E::A(n)", "n"),
        ("enum E { A(i64) }\n", "E", "E::A(0)", "7"),
    ] {
        let source = |fallback| {
            format!(
                "{decl}{}",
                pick(
                    &format!("Opt[Opt[{ty}]]"),
                    &format!("Some(Some({head})) => {value}, Some(Some(_)) => {fallback}, _ => 0")
                )
            )
        };
        check(&source("1"), None);
        check(&source("false"), Some(("MATCH_ARM_TYPE_MISMATCH", "false")));
    }
}

#[test]
fn nested_structural_overlap_does_not_change_mandatory_checks() {
    let source = |arms: &str| format!("enum E {{ A(i64)\nB }}\n{}", pick("Opt[Res[E, i64]]", arms));
    let broad = "Some(Ok(E::A(_)))";
    let narrow = "Some(Ok(E::A(1)))";
    check(
        &source(&format!("{broad} => 1, {narrow} => 2, _ => 0")),
        None,
    );
    check(
        &source(&format!("{broad} => 1, {narrow} => false, _ => 0")),
        Some(("MATCH_ARM_TYPE_MISMATCH", "false")),
    );
    check(
        &source(&format!("{broad} => 1, {narrow} => 2")),
        Some(("MATCH_NON_EXHAUSTIVE", broad)),
    );
    check(
        &source(&format!("{narrow} => 1, {narrow} if flag => false, _ => 0")),
        Some((UNREACHABLE, narrow)),
    );
}

#[test]
fn a_nested_structural_duplicate_has_no_normal_entry_only_after_a_stopping_guard() {
    let pattern = "Some(Ok(E::A(1)))";
    let source = |guard: &str| {
        let arms = format!("{pattern} if {guard} => 1, {pattern} => false, _ => 0");
        format!(
            "enum E {{ A(i64)\nB }}\nfn test(n: i64) -> Bool = true\n{}",
            pick("Opt[Res[E, i64]]", &arms)
        )
    };
    check(&source("test({ return 7 })"), None);
    check(&source("flag"), Some(("MATCH_ARM_TYPE_MISMATCH", "false")));
}

#[test]
fn impossible_siblings_do_not_make_a_fallback_reachable() {
    for (decl, ty, sole) in [
        ("", "Opt[Never]", "None"),
        ("enum E { A(i64)\nDead(Never) }\n", "E", "E::A(_)"),
    ] {
        let arms = format!("Some(Some({sole})) => 1, Some(Some(_)) => false, _ => 0");
        let source = format!("{decl}{}", pick(&format!("Opt[Opt[{ty}]]"), &arms));
        check(&source, Some((UNREACHABLE, "Some(Some(_))")));
    }
    let source = format!(
        "enum E {{ Dead(Never)\nLive }}\n{}",
        pick("Opt[Opt[E]]", "Some(Some(E::Dead(..))) => false, _ => 0")
    );
    check(&source, Some((UNREACHABLE, "Some(Some(E::Dead(..)))")));
}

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
    use eglur_driver::CompileDisposition::{Rejected, Succeeded, Unsupported};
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
    for (arms, expected) in [
        ("None => 0, Some(_) => 1", Succeeded),
        ("Some(None) => 1, _ => 42", Succeeded),
        ("Some(None) if flag => 1, _ => 42", Succeeded),
        ("_ => 42, Some(Some(_)) => 0", Rejected),
        (
            "Some(Some(_)) => false, Some(None) => 1, None => 0",
            Unsupported,
        ),
        ("Some(None) => 1, None => 0", Unsupported),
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
            expected == Unsupported,
            "{arms}"
        );
        let outcome = CompileAttempt::finalize(session.seal(None).unwrap(), None).unwrap();
        assert_eq!(
            outcome.disposition(),
            expected,
            "{arms}: {}",
            outcome.render_human()
        );
        if let CompileAttempt::Rejected(r) = outcome {
            let [diagnostic] = r.errors().diagnostics() else {
                panic!("{arms}")
            };
            assert_eq!(diagnostic.code().as_str(), UNREACHABLE);
        }
    }
}

#[test]
fn generic_struct_fields_keep_their_flat_enum_payload_domain() {
    let declarations = "enum Leaf[T] { V(T) }\nstruct Cell[T] { field x: Leaf[T] }\n";
    for (ty, arms) in [
        ("i64", "Some(Some(_)) => 2, Some(None) => 1, None => 0"),
        ("Never", "Some(None) => 1, None => 0"),
    ] {
        check(
            &format!(
                "{declarations}{}",
                pick(&format!("Opt[Opt[Cell[{ty}]]]"), arms)
            ),
            None,
        );
    }
}
