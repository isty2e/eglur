use super::{branching_profile, diagnostic_codes, session};
use eglur_driver::{SupportProfile, SupportProfileId, TrustedCatalog};
use eglur_sema::{CompileCapability, PhaseProduct, ResolveCapability, TypecheckCapability};

#[test]
fn nested_residuals_distinguish_missing_and_covered_constructor_paths() {
    use super::pattern_checks::{check, pick};
    for (ty, paths) in [
        (
            "Opt[Res[i64, i64]]",
            &["Some(Ok(_))", "Some(Err(_))", "None"][..],
        ),
        ("Res[Opt[i64], i64]", &["Ok(Some(_))", "Ok(None)", "Err(_)"]),
        (
            "Res[i64, Opt[i64]]",
            &["Ok(_)", "Err(Some(_))", "Err(None)"],
        ),
        (
            "Res[Res[i64, i64], Opt[i64]]",
            &["Ok(Ok(_))", "Ok(Err(_))", "Err(Some(_))", "Err(None)"],
        ),
    ] {
        let arms = |skip, guarded| {
            paths
                .iter()
                .enumerate()
                .filter(|(i, _)| Some(*i) != skip)
                .map(|(i, p)| {
                    format!(
                        "{p}{} => {i}",
                        if Some(i) == guarded { " if flag" } else { "" }
                    )
                })
                .collect::<Vec<_>>()
                .join(", ")
        };
        check(&pick(ty, &arms(None, None)), None);
        for i in 0..paths.len() {
            check(
                &pick(ty, &arms(Some(i), None)),
                Some(("MATCH_NON_EXHAUSTIVE", paths[usize::from(i == 0)])),
            );
            check(
                &pick(ty, &arms(None, Some(i))),
                Some(("MATCH_NON_EXHAUSTIVE", paths[0])),
            );
        }
    }
}

#[test]
fn nested_tuple_entry_does_not_imply_complete_coverage() {
    use super::pattern_checks::{check, pick};

    let ty = "Opt[Res[(Bool, Bool), i64]]";
    check(&pick(ty, "Some(Ok((true, ..))) if flag => 1, _ => 0"), None);
    check(
        &pick(
            "Res[Opt[(i64, Str)], Bool]",
            r#"Ok(Some((_, "hit"))) => 1, _ => 0"#,
        ),
        None,
    );
    check(
        &pick(ty, "Some(Ok((true, _))) => 1, Some(Err(_)) => 2, None => 3"),
        Some(("MATCH_NON_EXHAUSTIVE", "Some(Ok((true, _)))")),
    );
    check(
        &pick(
            ty,
            "Some(Ok((true, _))) => 1, Some(Ok((true, false))) => false, _ => 3",
        ),
        Some(("MATCH_ARM_TYPE_MISMATCH", "false")),
    );
    check(
        &pick(
            "Opt[Res[(Bool, Never), i64]]",
            "Some(Ok((true, ..))) => 1, _ => 0",
        ),
        Some(("MATCH_UNREACHABLE_ARM", "Some(Ok((true, ..)))")),
    );
}

#[test]
fn nested_tuple_entry_is_impossible_when_an_omitted_field_is_never() {
    use super::pattern_checks::{check, pick};

    let pattern = "Some(Ok(Some(Some((true, ..)))))";
    let arms = format!("{pattern} => 1, _ => 0");
    check(
        &pick("Opt[Res[Opt[Opt[(Bool, Never)]], i64]]", &arms),
        Some(("MATCH_UNREACHABLE_ARM", pattern)),
    );
    check(&pick("Opt[Res[Opt[Opt[(Bool, Bool)]], i64]]", &arms), None);
}

#[test]
fn constructor_constrained_tuples_cannot_match_an_empty_payload() {
    use super::pattern_checks::{check, pick};

    for suffix in ["..", "_"] {
        let inner = format!("(None, {suffix})");
        for (ty, pattern) in [
            (
                "Opt[Opt[Res[(Opt[Bool], Never), Bool]]]",
                format!("Some(Some(Ok({inner})))"),
            ),
            (
                "Res[Bool, Res[Bool, Res[Bool, (Opt[Bool], (Bool, Never))]]]",
                format!("Err(Err(Err({inner})))"),
            ),
            (
                "Opt[Opt[Res[(Opt[(Opt[Bool], Bool)], Opt[(Opt[Bool], Never)]), Bool]]]",
                format!("Some(Some(Ok((Some((None, ..)), Some({inner})))))"),
            ),
        ] {
            let source = pick(ty, &format!("{pattern} if flag => 1, _ => 0"));
            check(&source, Some(("MATCH_UNREACHABLE_ARM", &pattern)));
        }
    }
}

#[test]
fn nested_tuple_entry_stays_unknown_for_an_unclassified_field() {
    use super::pattern_checks::attempt;

    for (ty, arms) in [
        (
            "Opt[Res[(Bool, Root), i64]]",
            "Some(Ok((true, _))) => 1, _ => 0",
        ),
        (
            "Opt[Res[Opt[Opt[(Bool, Root)]], i64]]",
            "Some(Ok(Some(Some((true, ..))))) => 1, _ => 0",
        ),
        (
            "Opt[Opt[Res[(Opt[Bool], Root), Bool]]]",
            "Some(Some(Ok((None, ..)))) => 1, _ => 0",
        ),
    ] {
        let result = attempt(&with_unknown_payload(ty, arms));
        let eglur_driver::CompileAttempt::Unsupported(missing) = &result else {
            panic!(
                "{ty}: {:?}\n{}",
                result.disposition(),
                result.render_human()
            );
        };
        let coverage = CompileCapability::Typecheck(TypecheckCapability::AnalyzePatternCoverage);
        assert!(
            missing
                .trace()
                .trace()
                .missing()
                .any(|entry| entry.capability() == coverage),
            "{ty}: {}",
            result.render_human()
        );
    }
}

#[test]
fn deeper_opaque_rows_do_not_establish_a_gap_but_an_absent_sibling_does() {
    use super::pattern_checks::{attempt, check, pick};
    let ty = "Opt[Res[Opt[i64], i64]]";
    let arms = "Some(Ok(Some(_))) => 1, Some(Ok(None)) => 2, Some(Err(_)) => 3";
    check(
        &pick(ty, arms),
        Some(("MATCH_NON_EXHAUSTIVE", "Some(Ok(Some(_)))")),
    );
    let result = attempt(&pick(ty, &format!("{arms}, None => 0")));
    assert!(
        matches!(result, eglur_driver::CompileAttempt::Unsupported(_)),
        "{}",
        result.render_human()
    );

    let ty = "Opt[Res[Res[i64, (Never, i64)], i64]]";
    let arms = "None => 0, Some(Ok(Err(..))) => false, Some(Ok(Ok(_))) => 1, Some(Err(_)) => 2";
    check(
        &pick(ty, arms),
        Some(("MATCH_UNREACHABLE_ARM", "Some(Ok(Err(..)))")),
    );

    let ty = "Opt[Res[(Opt[(Never, i64)], i64), Bool]]";
    let arms = "None => 0, Some(Ok((Some(_), 1))) => false, Some(Ok(_)) => 1, Some(Err(_)) => 2";
    let result = attempt(&pick(ty, arms));
    assert!(
        matches!(result, eglur_driver::CompileAttempt::Unsupported(_)),
        "{}",
        result.render_human()
    );
}

#[test]
fn ordinary_residual_matches_require_only_possible_heads() {
    use super::pattern_checks::{check, pick};
    for (ty, only, impossible) in [
        ("Opt[Never]", "None", "Some(..)"),
        ("Opt[Box[Never]]", "None", "Some(_)"),
        ("Res[Never, Str]", "Err(_)", "Ok(_)"),
        ("Res[i64, (Bool, Never)]", "Ok(_)", "Err(..)"),
    ] {
        check(&pick(ty, &format!("{only} => 1")), None);
        for arms in [
            format!("{impossible} => false, {only} => 1"),
            format!("{only} => 1, {impossible} if flag => false"),
        ] {
            check(
                &pick(ty, &arms),
                Some(("MATCH_UNREACHABLE_ARM", impossible)),
            );
        }
        check(
            &pick(ty, &format!("{only} => 1, _ => false")),
            Some(("MATCH_UNREACHABLE_ARM", "_")),
        );
        check(
            &pick(ty, &format!("{only} if flag => 1")),
            Some(("MATCH_NON_EXHAUSTIVE", only)),
        );
    }
    check(
        &pick("Res[Never, Never]", "_ => 1"),
        Some(("MATCH_UNREACHABLE_ARM", "_")),
    );
    check(
        &pick("Opt[i64]", "None => 1"),
        Some(("MATCH_NON_EXHAUSTIVE", "None")),
    );
    check(
        &pick("Res[Never, Str]", "Ok(_) if 123 => false, Err(_) => 1"),
        Some(("MATCH_GUARD_TYPE_MISMATCH", "123")),
    );
    check(
        &pick("Opt[Never]", "a @ Some(_) => 1, b @ Some(_) => 2, _ => 0"),
        Some(("MATCH_UNREACHABLE_ARM", "a @ Some(_)")),
    );
    check(
        &format!(
            "enum List {{ Next(Box[List])\nEnd }}\n{}",
            pick("Opt[List]", "Some(_) => 0, None => 1")
        ),
        None,
    );
}

fn with_unknown_payload(ty: &str, arms: &str) -> String {
    let body = super::pattern_checks::pick(ty, arms);
    format!(
        "enum A[T] {{ Next(Box[A[i64]]) }}\nenum Root {{ First(A[i64])\nSecond(A[Bool]) }}\n{body}"
    )
}

#[test]
fn proven_match_errors_survive_irrelevant_entry_uncertainty() {
    use super::pattern_checks::check;
    for (ty, shadowed, partial) in [
        ("Res[Root, i64]", "Err(0)", "Err(1)"),
        ("Res[Root, Opt[i64]]", "Err(None)", "Err(Some(_))"),
    ] {
        for arms in [
            format!("Err(_) => 1, Ok(_) => 0, {shadowed} => 2"),
            format!("Err(_) => 1, {shadowed} => 2, Ok(_) => 0"),
            format!("Ok(_) => 0, Err(_) => 1, {shadowed} => 2"),
        ] {
            check(
                &with_unknown_payload(ty, &arms),
                Some(("MATCH_UNREACHABLE_ARM", shadowed)),
            );
        }
        for arms in [
            format!("{partial} => 1, Ok(_) => 0"),
            format!("Ok(_) => 0, {partial} => 1"),
        ] {
            let first = arms.split_once(" =>").unwrap().0;
            check(
                &with_unknown_payload(ty, &arms),
                Some(("MATCH_NON_EXHAUSTIVE", first)),
            );
        }
    }
}

#[test]
fn uncertain_first_result_mismatch_does_not_blame_coverage_or_a_later_join() {
    use super::pattern_checks::attempt;
    for (ty, shadowed, partial) in [
        ("Res[Root, i64]", "Err(0)", "Err(1)"),
        ("Res[Root, Opt[i64]]", "Err(None)", "Err(Some(_))"),
    ] {
        for arms in [
            format!("Err(_) => 1, Ok(_) => false, {shadowed} => 2"),
            format!("Err(_) => 1, {shadowed} => 2, Ok(_) => false"),
            format!("{partial} => 1, Ok(_) => false"),
            format!("{partial} => 1, Ok(_) => false, Err(_) => \"later\""),
            format!("Ok(_) => false, {partial} => 1, Err(_) => \"later\""),
        ] {
            let source = with_unknown_payload(ty, &arms);
            let result = attempt(&source);
            let eglur_driver::CompileAttempt::Unsupported(missing) = &result else {
                panic!("{source}\n{}", result.render_human());
            };
            assert!(
                missing.diagnostics().diagnostics().is_empty(),
                "{source}\n{}",
                result.render_human()
            );
            assert!(
                missing
                    .trace()
                    .trace()
                    .missing()
                    .any(|entry| entry.capability()
                        == CompileCapability::Typecheck(
                            TypecheckCapability::AnalyzePatternCoverage
                        ))
            );
        }
    }
}

#[test]
fn written_validation_and_settled_joins_precede_match_coverage() {
    use super::pattern_checks::{check, pick};

    check(
        &pick(
            "Opt[Opt[Res[(Opt[Bool], Never), Bool]]]",
            "Some(Some(Ok((None, ..)))) if 123 => 1, _ => 0",
        ),
        Some(("MATCH_GUARD_TYPE_MISMATCH", "123")),
    );

    for (ty, shadowed, partial) in [
        ("Res[Root, i64]", "Err(0)", "Err(1)"),
        ("Res[Root, Opt[i64]]", "Err(None)", "Err(Some(_))"),
    ] {
        let source = |arms: &str| {
            format!(
                "fn test(n: i64) -> Bool = true\n{}",
                with_unknown_payload(ty, arms)
            )
        };
        check(
            &source(&format!(
                "{partial} => 1, Err(_) => false, Ok(_) => \"later\""
            )),
            Some(("MATCH_ARM_TYPE_MISMATCH", "false")),
        );
        check(
            &source(&format!(
                "Err(_) => 1, Ok(_) => false, {shadowed} if 123 => 1"
            )),
            Some(("MATCH_GUARD_TYPE_MISMATCH", "123")),
        );
        check(
            &source(&format!(
                "Err(_) => 1, Ok(_) if test({{ return 7 }}) => false, {shadowed} => 2"
            )),
            Some(("MATCH_UNREACHABLE_ARM", shadowed)),
        );
    }
}

#[test]
fn ordinary_residuals_do_not_invent_a_value_for_unclassified_payloads() {
    use super::pattern_checks::{attempt, check};
    use eglur_driver::CompileAttempt;
    let source = with_unknown_payload;
    for (ty, arms) in [
        ("Opt[Root]", "None => 0"),
        ("Opt[Root]", "None => 1, Some(_) => false"),
        ("Res[Root, i64]", "Err(_) => 1, _ => false"),
    ] {
        let result = attempt(&source(ty, arms));
        assert!(
            matches!(result, CompileAttempt::Unsupported(_)),
            "{arms}: {}",
            result.render_human()
        );
    }
    check(&source("Opt[Root]", "_ => 1"), None);
    check(
        &source("Opt[Root]", "Some(_) => 1"),
        Some(("MATCH_NON_EXHAUSTIVE", "Some(_)")),
    );
    check(
        &source("Res[Root, i64]", "Err(1) => 1"),
        Some(("MATCH_NON_EXHAUSTIVE", "Err(1)")),
    );
    check(
        &source("Opt[Root]", "_ => 1, Some(_) => false"),
        Some(("MATCH_UNREACHABLE_ARM", "Some(_)")),
    );
    let opaque = source("Res[Root, One]", "Err(One::A(_)) => 1, _ => false");
    let result = attempt(&format!("enum One {{ A(i64) }}\n{opaque}"));
    assert!(
        matches!(result, CompileAttempt::Unsupported(_)),
        "{}",
        result.render_human()
    );
}

#[test]
fn impossible_residual_paths_do_not_count_as_missing_or_reachable() {
    use super::pattern_checks::{check, pick};
    let ty = "Res[Never, Opt[i64]]";
    check(&pick(ty, "Err(Some(_)) => 1, Err(None) => 2"), None);
    check(
        &pick(ty, "Err(None) => 2"),
        Some(("MATCH_NON_EXHAUSTIVE", "Err(None)")),
    );
    check(
        &pick(ty, "Err(_) => 1, Ok(_) => false"),
        Some(("MATCH_UNREACHABLE_ARM", "Ok(_)")),
    );
}

#[test]
fn nested_residual_guard_exit_only_removes_its_path_from_result_typing() {
    use super::pattern_checks::{check, pick};
    let source = |rest: &str| {
        format!(
            "fn test(n: i64) -> Bool = true\n{}",
            pick(
                "Opt[Res[i64, i64]]",
                &format!("None => 0, Some(Ok(_)) if test({{ return 7 }}) => 1, {rest}")
            )
        )
    };
    check(&source("Some(Ok(_)) => false, Some(Err(_)) => 2"), None);
    check(
        &source("Some(Err(_)) => false, Some(Ok(_)) => 2"),
        Some(("MATCH_ARM_TYPE_MISMATCH", "false")),
    );
    check(
        &source("Some(Err(_)) => 2"),
        Some(("MATCH_NON_EXHAUSTIVE", "None")),
    );
    check(
        &pick(
            "Opt[Res[i64, i64]]",
            "Some(Ok(_)) => 1, Some(Err(_)) => 2, Some(_) => false, None => 3",
        ),
        Some(("MATCH_UNREACHABLE_ARM", "Some(_)")),
    );

    let arms = "Ok(None) => 1, Ok(_) if test({ return 7 }) => 2, _ => false";
    for (error, expected) in [
        ("(Never, i64)", None),
        ("(Bool, i64)", Some(("MATCH_ARM_TYPE_MISMATCH", "false"))),
    ] {
        let body = pick(&format!("Res[Opt[i64], {error}]"), arms);
        check(&format!("fn test(n: i64) -> Bool = true\n{body}"), expected);
    }
}

#[test]
fn opaque_payloads_alone_are_not_counterexamples_in_a_flat_residual() {
    use super::pattern_checks::{attempt, check, pick};
    let source = |arms: &str| format!("enum Choice {{ A(i64)\nB }}\n{}", pick("Opt[Choice]", arms));
    let arms = "Some(Choice::A(_)) => 1, Some(Choice::B) => 2";
    check(
        &source(arms),
        Some(("MATCH_NON_EXHAUSTIVE", "Some(Choice::A(_))")),
    );
    let result = attempt(&source(&format!("{arms}, None => 0")));
    assert!(
        matches!(result, eglur_driver::CompileAttempt::Unsupported(_)),
        "{}",
        result.render_human()
    );
}

#[test]
fn ordinary_residuals_follow_declared_storage_and_catalog_facts() {
    use super::pattern_checks::{check, pick};
    for (leaf, arms, expected) in [
        ("i64", "None => 0, Some(_) => 1", None),
        ("i64", "None => 0", Some(("MATCH_NON_EXHAUSTIVE", "None"))),
        ("Never", "None => 0", None),
        (
            "Never",
            "dead @ Some(_) => 0, _ => 1",
            Some(("MATCH_UNREACHABLE_ARM", "dead @ Some(_)")),
        ),
    ] {
        let source = format!(
            "struct Point {{ field x: {leaf} }}\nstruct Line {{ field start: Point }}\nenum Shape {{ Line(Line) }}\n{}",
            pick("Opt[Shape]", arms)
        );
        check(&source, expected);
    }
    check(
        &format!(
            "import std::io::TextError\n{}",
            pick("Res[i64, TextError]", "Ok(_) => 0, Err(_) => 1")
        ),
        None,
    );
}

#[test]
fn a_changed_generic_argument_does_not_reuse_its_root_payload_fact() {
    use super::pattern_checks::{attempt, check};
    use eglur_driver::CompileAttempt;
    let decl = "enum A[T] { Next(Box[A[Never]], T) }";
    let empty = "fn empty(x: Opt[A[Never]]) -> i64 = match x { None => 0 }";
    let cut = "fn cut(x: Opt[A[i64]]) -> i64 = match x { None => 0 }";
    let main = "fn main!() -> Unit = ()";
    check(&format!("{decl}\n{empty}\n{main}\n"), None);
    for (first, second) in [(empty, cut), (cut, empty)] {
        let result = attempt(&format!("{decl}\n{first}\n{second}\n{main}\n"));
        assert!(
            matches!(result, CompileAttempt::Unsupported(_)),
            "{}",
            result.render_human()
        );
    }
}

#[test]
fn ordinary_residuals_without_inhabitance_require_it_only_for_unsettled_heads() {
    use super::generic_residuals::NESTED_FIELDS;
    use super::pattern_checks::pick;
    use eglur_driver::CompileDisposition::{Rejected, Succeeded, Unsupported};
    use eglur_driver::{CompileAttempt, ProgramMode};
    let full = SupportProfile::semantic_core_v1();
    let cap = CompileCapability::Typecheck(TypecheckCapability::AnalyzeInhabitance);
    let profile = SupportProfile::compile_only(
        full.schema(),
        SupportProfileId::new("ordinary-residual-without-inhabitance").unwrap(),
        full.compile_capabilities().filter(|c| *c != cap),
    )
    .unwrap();
    let catalog = TrustedCatalog::first_slice().unwrap();
    for (ty, arms, expected, code) in [
        (
            "Opt[Res[i64, i64]]",
            "Some(Ok(_)) => 0, Some(Err(_)) => 1, None => 2",
            Succeeded,
            None,
        ),
        (
            "Res[Opt[Never], i64]",
            "Err(_) => 0, Ok(None) => 1",
            Unsupported,
            None,
        ),
        (
            "Res[Opt[Never], i64]",
            "Ok(None) => 1",
            Rejected,
            Some("MATCH_NON_EXHAUSTIVE"),
        ),
        ("Opt[Never]", "_ => 0", Succeeded, None),
        (
            "Opt[Opt[Res[(Opt[Bool], Never), Bool]]]",
            "Some(Some(Ok((None, ..)))) => 1, _ => 0",
            Unsupported,
            None,
        ),
        ("Opt[Outer[Never]]", "None => 0", Unsupported, None),
        ("Res[Outer[i64], Never]", "_ => 1", Unsupported, None),
        ("Opt[Outer[Never]]", "_ => 1", Succeeded, None),
        (
            "Opt[Outer[std::io::TextError]]",
            "None => 0, Some(_) => 1",
            Unsupported,
            None,
        ),
        ("Opt[Outer[std::io::TextError]]", "_ => 0", Succeeded, None),
        (
            "Res[i64, std::io::TextError]",
            "Ok(_) => 0, Err(_) => 1",
            Unsupported,
            None,
        ),
        (
            "Opt[Outer[Never]]",
            "Some(_) if 123 => 1, _ => 0",
            Rejected,
            Some("MATCH_GUARD_TYPE_MISMATCH"),
        ),
        ("Opt[Never]", "None => 0", Unsupported, None),
        (
            "Opt[Never]",
            "Some(_) => 1",
            Rejected,
            Some("MATCH_NON_EXHAUSTIVE"),
        ),
        ("Opt[Never]", "Some(..) => false, _ => 0", Unsupported, None),
        (
            "Opt[Never]",
            "a @ Some(_) => 1, b @ Some(_) => 2, _ => 0",
            Rejected,
            Some("MATCH_UNREACHABLE_ARM"),
        ),
        ("Res[Never, Str]", "_ => 0", Succeeded, None),
        ("Res[Never, Str]", "Err(_) => 0", Unsupported, None),
        (
            "Res[i8, NumericError]",
            "Ok(_) => 0, Err(_) => 1",
            Succeeded,
            None,
        ),
        (
            "Opt[i64]",
            "None => 0",
            Rejected,
            Some("MATCH_NON_EXHAUSTIVE"),
        ),
        (
            "Opt[Never]",
            "None if flag => 0",
            Rejected,
            Some("MATCH_NON_EXHAUSTIVE"),
        ),
        (
            "Opt[Never]",
            "_ => 0, Some(_) => false",
            Rejected,
            Some("MATCH_UNREACHABLE_ARM"),
        ),
        (
            "Opt[Never]",
            "Some(_) if 123 => 1, _ => 0",
            Rejected,
            Some("MATCH_GUARD_TYPE_MISMATCH"),
        ),
    ] {
        let mut s = session(&format!("{NESTED_FIELDS}\n{}", pick(ty, arms)));
        let analysis = s
            .resolve_for(ProgramMode::Executable, &profile, Some(&catalog))
            .unwrap();
        assert_eq!(
            analysis.trace().missing().any(|d| d.capability() == cap),
            expected == Unsupported,
            "{ty}: {arms}"
        );
        let sealed = s.seal(None).unwrap();
        assert_eq!(
            diagnostic_codes(sealed.diagnostics()),
            code.into_iter().collect::<Vec<_>>(),
            "{ty}: {arms}"
        );
        let result = CompileAttempt::finalize(sealed, None).unwrap();
        assert_eq!(
            result.disposition(),
            expected,
            "{ty}: {arms}: {}",
            result.render_human()
        );
    }
}

#[test]
fn residual_heads_contribute_variant_coverage_not_irrefutable_bindings() {
    let catalog = TrustedCatalog::first_slice().unwrap();
    for (arms, expected) in [
        ("None => 0, Some(value) => value", None),
        ("Some(value) => value, None => 0", None),
        ("None => 0", Some("MATCH_NON_EXHAUSTIVE")),
        (
            "None => 0, None => 1, Some(value) => value",
            Some("MATCH_UNREACHABLE_ARM"),
        ),
        ("None => 0, _ => 1", None),
        (
            "None if false => 0, Some(value) => value",
            Some("MATCH_NON_EXHAUSTIVE"),
        ),
    ] {
        let source = format!("fn f(input: Opt[i64]) -> i64 = match input {{ {arms} }}\n");
        let mut session = session(&source);
        let analysis = session
            .resolve(&branching_profile(), Some(&catalog))
            .unwrap();
        let names = analysis.resolution().unwrap().names();
        assert!(
            names
                .locals()
                .iter()
                .all(|local| local.name().text() != "None"),
            "{arms}"
        );
        assert_eq!(
            diagnostic_codes(&session.into_diagnostics(None)),
            expected.into_iter().collect::<Vec<_>>(),
            "{arms}"
        );
    }
}

#[test]
fn residual_heads_keep_nominal_and_payload_diagnostics() {
    let catalog = TrustedCatalog::first_slice().unwrap();
    for (ty, pattern, expected) in [
        ("Opt[i64]", "Some", "PATTERN_PAYLOAD_FORM_MISMATCH"),
        ("Res[i64, Str]", "Ok", "PATTERN_PAYLOAD_FORM_MISMATCH"),
        ("Res[i64, Str]", "Err", "PATTERN_PAYLOAD_FORM_MISMATCH"),
        ("Opt[i64]", "None()", "PATTERN_PAYLOAD_FORM_MISMATCH"),
        ("Opt[i64]", "None {}", "PATTERN_PAYLOAD_FORM_MISMATCH"),
        (
            "Opt[i64]",
            "Some { value }",
            "PATTERN_PAYLOAD_FORM_MISMATCH",
        ),
        (
            "Res[i64, Str]",
            "Ok { value }",
            "PATTERN_PAYLOAD_FORM_MISMATCH",
        ),
        (
            "Res[i64, Str]",
            "Err { value }",
            "PATTERN_PAYLOAD_FORM_MISMATCH",
        ),
        ("Opt[i64]", "Some()", "PATTERN_ARITY_MISMATCH"),
        ("i64", "None", "PATTERN_TYPE_MISMATCH"),
        ("Res[i64, Str]", "Some(value)", "PATTERN_TYPE_MISMATCH"),
        ("i64", "Some { value }", "PATTERN_TYPE_MISMATCH"),
    ] {
        let source = format!("fn f(input: {ty}) -> i64 = match input {{ {pattern} => 0 }}\n");
        let mut session = session(&source);
        session
            .resolve(&branching_profile(), Some(&catalog))
            .unwrap();
        assert_eq!(
            diagnostic_codes(&session.into_diagnostics(None)),
            [expected],
            "{source}"
        );
    }
}

#[test]
fn residual_spelling_in_binding_roles_does_not_shadow_match_heads() {
    let catalog = TrustedCatalog::first_slice().unwrap();
    for source in [
        "fn f(None: i64, input: Opt[i64]) -> i64 = match input { None => None, Some(v) => v }\n",
        "fn f(Some: i64, input: Opt[i64]) -> i64 = match input { None => Some, Some(v) => v }\n",
        "fn f(Ok: i64, Err: i64, input: Res[i64, i64]) -> i64 = match input { Ok(v) => Ok, Err(e) => Err }\n",
        "fn f(input: Opt[i64]) -> i64 { let None = 3\nlet Some = 4\nyield match input { None => None, Some(v) => Some } }\n",
        "fn f(input: Opt[i64]) -> Opt[i64] = match input { None @ None => None, Some @ Some(_) => Some }\n",
        "fn f(None: i64) -> i64 = None\nfn g() -> i64 { let Ok = 4\nyield Ok }\n",
        "fn f(input: Opt[Opt[i64]]) -> i64 = match input { Some(None) => 1, Some(Some(v)) => v, None => 0 }\n",
        "fn f(input: (Opt[i64], i64)) -> i64 = match input { ((None), n) => n, (Some(v), _) => v, _ => 0 }\n",
    ] {
        let mut session = session(source);
        session
            .resolve(&branching_profile(), Some(&catalog))
            .unwrap();
        assert!(
            diagnostic_codes(&session.into_diagnostics(None)).is_empty(),
            "{source}"
        );
    }
}

#[test]
fn unavailable_residual_head_resolution_cannot_seal_a_checked_program() {
    let catalog = TrustedCatalog::first_slice().unwrap();
    let full = SupportProfile::semantic_core_v1();
    let removed = CompileCapability::Resolve(ResolveCapability::ResolveTrustedExternalNames);
    let reduced = SupportProfile::compile_only(
        full.schema(),
        SupportProfileId::new("residual-pattern-reduced-v1").unwrap(),
        full.compile_capabilities()
            .filter(|capability| *capability != removed),
    )
    .unwrap();
    let mut session =
        session("fn f(input: Opt[i64]) -> i64 = match input { None => 0, Some(v) => v }\n");
    let analysis = session.resolve(&reduced, Some(&catalog)).unwrap();
    assert!(
        analysis
            .trace()
            .missing()
            .any(|entry| entry.capability() == removed)
    );
    let sealed = session.seal(None).unwrap();
    assert!(sealed.checked_program().is_none());
    assert!(diagnostic_codes(sealed.diagnostics()).is_empty());
}

#[test]
fn a_resolved_residual_head_is_not_an_ownership_binding() {
    let catalog = TrustedCatalog::first_slice().unwrap();
    let mut session = session(concat!(
        "fn discharge(input: Opt[i64], root: Own[i64]) -> i64 = match input {\n",
        "  None => { drop_own move root\nyield 0 },\n",
        "  Some(value) => { drop_own move root\nyield value }\n",
        "}\n",
    ));
    let analysis = session
        .resolve(&SupportProfile::semantic_core_v1(), Some(&catalog))
        .unwrap();
    let resolution = analysis.resolution().unwrap();
    let PhaseProduct::Performed(facts) = resolution.ownership_facts() else {
        panic!("ownership analysis must run");
    };
    assert!(facts.is_complete());
    assert!(
        resolution
            .names()
            .locals()
            .iter()
            .all(|local| local.name().text() != "None")
    );
    assert!(analysis.trace().missing().next().is_none());
    let sealed = session.seal(None).unwrap();
    assert!(sealed.checked_program().is_some());
    assert!(diagnostic_codes(sealed.diagnostics()).is_empty());
}

#[test]
fn residual_heads_do_not_turn_an_unsupported_closure_into_a_checked_program() {
    let catalog = TrustedCatalog::first_slice().unwrap();
    let mut session = session(concat!(
        "fn f(None: i64, input: Opt[i64]) -> i64 {\n",
        "  let pick: Fn() -> i64 = {|| match input { None => None, Some(v) => v }}\n",
        "  yield pick()\n",
        "}\n",
    ));
    let analysis = session
        .resolve(&SupportProfile::semantic_core_v1(), Some(&catalog))
        .unwrap();
    assert!(analysis.trace().missing().any(|entry| {
        entry.capability() == CompileCapability::Typecheck(TypecheckCapability::CheckClosures)
    }));
    assert_eq!(
        analysis
            .resolution()
            .unwrap()
            .names()
            .locals()
            .iter()
            .filter(|local| local.name().text() == "None")
            .count(),
        1
    );
    let sealed = session.seal(None).unwrap();
    assert!(sealed.checked_program().is_none());
    assert!(diagnostic_codes(sealed.diagnostics()).is_empty());
}
