use super::pattern_checks::attempt;
use super::pattern_checks::{check, pick};
use eglur_driver::CompileDisposition;

#[test]
fn single_field_coverage_uses_the_scrutinee_field_domain() {
    let decl = "enum Light { Off\nLow\nHigh }\nenum Reply { Stop\nData(Bool) }\n";
    for (field, patterns) in [
        ("Bool", vec!["true", "false"]),
        ("Light", vec!["Light::Off", "Light::Low", "Light::High"]),
        (
            "Reply",
            vec!["Reply::Stop", "Reply::Data(true)", "Reply::Data(false)"],
        ),
        ("Opt[Bool]", vec!["None", "Some(true)", "Some(false)"]),
        ("Res[Bool, Bool]", vec!["Ok(_)", "Err(_)"]),
    ] {
        let arms = patterns
            .iter()
            .map(|p| format!("(_, {p}, ..) => 1"))
            .collect::<Vec<_>>();
        let program = |arms: &[String]| {
            format!(
                "{decl}{}",
                pick(&format!("(Bool, {field}, i64)"), &arms.join(", "))
            )
        };
        check(&program(&arms), None);
        check(
            &program(&arms[..arms.len() - 1]),
            Some(("MATCH_NON_EXHAUSTIVE", &format!("(_, {}, ..)", patterns[0]))),
        );
    }
}

#[test]
fn a_complete_column_needs_no_help_from_other_columns() {
    check(
        &pick(
            "(Bool, Bool)",
            "(true, _) => 0, (_, true) => 1, (_, false) => 2",
        ),
        None,
    );
    check(
        &pick("(Bool, Bool)", "a @ ((true, _)) => 0, (false, ..) => 1"),
        None,
    );
    for arms in [
        "(true, true) => 0, (false, false) => 1",
        "(true, _) => 0, (_, true) => 1",
        "(true, _) => 0, (false, true) => 1, (false, false) => 2",
    ] {
        assert_eq!(
            attempt(&pick("(Bool, Bool)", arms)).disposition(),
            CompileDisposition::Unsupported,
            "{arms}"
        );
    }
    check(
        &pick("(Bool, Bool)", "(true, _) => 0, (false, _) if true => 1"),
        Some(("MATCH_NON_EXHAUSTIVE", "(true, _)")),
    );
}

#[test]
fn a_complete_column_does_not_remove_a_later_arm() {
    let arms = "(true, _) => 0, (false, _) => 1, _ => false";
    check(
        &pick("(Bool, Bool)", arms),
        Some(("MATCH_ARM_TYPE_MISMATCH", "false")),
    );
    let source = "fn f(x: (Bool, Bool), r: Own[i64]) -> Unit = match x { (true, _) => { drop_own move r }, (false, _) => { drop_own move r }, _ => () }\nfn main!() -> Unit = ()";
    let result = attempt(source);
    let eglur_driver::CompileAttempt::Rejected(errors) = result else {
        panic!("{}", result.render_human())
    };
    assert_eq!(
        errors.errors().first_error().code().as_str(),
        "OWNERSHIP_PATH_UNBALANCED"
    );
}

#[test]
fn field_literals_use_the_matched_integer_type() {
    let arms = (0..=255)
        .map(|n| format!("({n}, ..) => 0"))
        .collect::<Vec<_>>();
    check(&pick("(u8, Bool)", &arms.join(", ")), None);
    for (ty, rows) in [("u8", &arms[..255]), ("i64", arms.as_slice())] {
        check(
            &pick(&format!("({ty}, Bool)"), &rows.join(", ")),
            Some(("MATCH_NON_EXHAUSTIVE", "(0, ..)")),
        );
    }
}

#[test]
fn field_evidence_does_not_decide_an_unclassified_arm_or_empty_product() {
    let decl = "enum A[T] { Next(Box[A[i64]]) }\nenum Root { First(A[i64])\nSecond(A[Bool]) }\n";
    let cases = [
        ("(Opt[Root], Bool)", "(Some(_), _) => 1, (None, _) => 2"),
        (
            "(Res[Root, i64], Bool)",
            "(Ok(_), _) if flag => 1, (_, true) => 2, (_, false) => 3",
        ),
        ("(Bool, Never)", "(true, ..) => 1, (false, ..) => 2"),
    ];
    for (ty, arms) in cases {
        let source = format!("{decl}{}", pick(ty, arms));
        assert_eq!(
            attempt(&source).disposition(),
            CompileDisposition::Unsupported,
            "{source}"
        );
    }
    for arms in [
        "(true, _) => 1, (false, _) => 2, (_, Some(_)) if flag => 3",
        "(_, Some(_)) if flag => 3, (true, _) => 1",
    ] {
        check(
            &pick("(Bool, Opt[Never])", arms),
            Some(("MATCH_UNREACHABLE_ARM", "(_, Some(_))")),
        );
    }
}

#[test]
fn a_nonreturning_guard_does_not_supply_unconditional_field_coverage() {
    let program = |arms: &str| {
        format!(
            "fn test(x: i64) -> Bool = false\n{}",
            pick("(Bool, Bool)", arms)
        )
    };
    let prefix = "(true, _) if test({ return 7 }) => 1, (false, _) => 2";
    check(
        &program(prefix),
        Some(("MATCH_NON_EXHAUSTIVE", "(true, _)")),
    );
    assert_eq!(
        attempt(&program(&format!("{prefix}, (true, _) => 3"))).disposition(),
        CompileDisposition::Unsupported
    );
}

#[test]
fn tuple_arms_cannot_select_an_impossible_variant() {
    let decl = "enum Cell[T] { Live\nDead(T, Bool) }\n";
    for (field, pattern) in [
        ("Opt[Never]", "(_, Some(_))"),
        ("Res[i64, Never]", "(true, Err(..))"),
        ("Cell[Never]", "(_, Cell::Dead(..))"),
        ("Opt[Cell[Never]]", "(true, Some(Cell::Dead(..)))"),
    ] {
        for guard in ["", " if flag"] {
            let arms = format!("{pattern}{guard} => 1, _ => 2");
            let source = format!("{decl}{}", pick(&format!("(Bool, {field})"), &arms));
            check(&source, Some(("MATCH_UNREACHABLE_ARM", pattern)));
        }
    }
    check(
        &pick("(Bool, Opt[i64])", "(true, Some(_)) if flag => 1, _ => 2"),
        None,
    );
    let source = format!(
        "enum Tag {{ Data(Opt[i64])\nDead(Never) }}\n{}",
        pick("(Tag, Bool)", "(Tag::Dead(..), _) => 0, _ => 1")
    );
    check(
        &source,
        Some(("MATCH_UNREACHABLE_ARM", "(Tag::Dead(..), _)")),
    );
}

#[test]
fn tuple_variant_requirements_in_a_reduced_profile() {
    use eglur_driver::{
        CompileAttempt, CompileDisposition, ProgramMode, SupportProfile, SupportProfileId,
        TrustedCatalog,
    };
    use eglur_sema::{CompileCapability, TypecheckCapability};
    let cap = CompileCapability::Typecheck(TypecheckCapability::AnalyzeInhabitance);
    let full = SupportProfile::semantic_core_v1();
    let reduced = SupportProfile::compile_only(
        full.schema(),
        SupportProfileId::new("tuple-coverage").unwrap(),
        full.compile_capabilities().filter(|c| *c != cap),
    )
    .unwrap();
    let catalog = TrustedCatalog::first_slice().unwrap();
    for (field, pattern, expected) in [
        ("Tag", "Tag::Dead(_)", CompileDisposition::Unsupported),
        ("Opt[Never]", "Some(_)", CompileDisposition::Unsupported),
        ("Tag", "Tag::Live", CompileDisposition::Succeeded),
        ("Opt[i64]", "Some(_)", CompileDisposition::Succeeded),
    ] {
        let source = format!(
            "enum Tag {{ Live\nDead(Never) }}\n{}",
            pick(
                &format!("({field}, Bool)"),
                &format!("({pattern}, _) => 1, _ => 2")
            )
        );
        let mut session = super::session(&source);
        let analysis = session
            .resolve_for(ProgramMode::Executable, &reduced, Some(&catalog))
            .unwrap();
        assert_eq!(
            analysis
                .trace()
                .missing()
                .any(|entry| entry.capability() == cap),
            expected == CompileDisposition::Unsupported,
            "{source}"
        );
        let attempt = CompileAttempt::finalize(session.seal(None).unwrap(), None).unwrap();
        assert_eq!(attempt.disposition(), expected, "{source}");
    }
}

#[test]
fn invalid_guard_precedes_impossible_tuple_variant() {
    check(
        &pick("(Bool, Opt[Never])", "(_, Some(_)) if 17 => 1, _ => 2"),
        Some(("MATCH_GUARD_TYPE_MISMATCH", "17")),
    );
}
