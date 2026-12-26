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
    for arms in [
        "(true, _) => 0, (false, _) => 1, _ => false",
        "(true | false, _) => 0, _ => false",
        "(true, _) | (false, _) => 0, _ => false",
    ] {
        check(
            &pick("(Bool, Bool)", arms),
            Some(("MATCH_ARM_TYPE_MISMATCH", "false")),
        );
    }
    for consumed in [
        "(true, _) => { drop_own move r }, (false, _) => { drop_own move r }",
        "(true | false, _) => { drop_own move r }",
    ] {
        let source = format!(
            "fn f(x: (Bool, Bool), r: Own[i64]) -> Unit = match x {{ {consumed}, _ => () }}\nfn main!() -> Unit = ()"
        );
        let result = attempt(&source);
        let eglur_driver::CompileAttempt::Rejected(errors) = result else {
            panic!("{}", result.render_human())
        };
        assert_eq!(
            errors.errors().first_error().code().as_str(),
            "OWNERSHIP_PATH_UNBALANCED"
        );
    }
}

#[test]
fn tuple_choice_tests_survive_a_complete_projection() {
    for arms in [
        "(true | false, true) => 0, (_, true) => 1, _ => 2",
        "(true | false, _) => 0, _ if flag => 1, _ => 2",
        "(true | false, true) => 0, (_, false) => 1",
        "(true | false, true | false) => 0",
    ] {
        check(&pick("(Bool, Bool)", arms), None);
    }
    for pattern in ["(true | false, _)", "(_, _)"] {
        let arms = format!("{pattern} => 0, {pattern} if flag => 1, _ => 2");
        check(
            &pick("(Bool, Bool)", &arms),
            Some(("MATCH_UNREACHABLE_ARM", pattern)),
        );
    }
    check(
        &pick("(Bool, Bool)", "(_, _) => 0, _ => 1"),
        Some(("MATCH_UNREACHABLE_ARM", "_")),
    );
    check(
        &pick(
            "((Bool, Bool), Bool)",
            "((true | false, _), _) => 0, _ => 1",
        ),
        None,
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
fn field_evidence_does_not_decide_an_unclassified_arm_or_invent_a_witness() {
    let decl = "enum A[T] { Next(Box[A[i64]]) }\nenum Root { First(A[i64])\nSecond(A[Bool]) }\n";
    let cases = [
        ("(Opt[Root], Bool)", "(Some(_), _) => 1, (None, _) => 2"),
        (
            "(Res[Root, i64], Bool)",
            "(Ok(_), _) if flag => 1, (_, true) => 2, (_, false) => 3",
        ),
        ("(Bool, Never)", "(true, ..) => 1"),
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

fn guarded_pair(arms: &str) -> String {
    format!(
        "fn test(x: i64) -> Bool = false\n{}",
        pick("(Bool, Bool)", arms)
    )
}

#[test]
fn a_nonreturning_guard_does_not_supply_unconditional_field_coverage() {
    let prefix = "(true, _) if test({ return 7 }) => 1, (false, _) => 2";
    check(
        &guarded_pair(prefix),
        Some(("MATCH_NON_EXHAUSTIVE", "(true, _)")),
    );
    assert_eq!(
        attempt(&guarded_pair(&format!("{prefix}, (true, _) => 3"))).disposition(),
        CompileDisposition::Unsupported
    );
    check(
        &guarded_pair("(true | false, _) if test({ return 7 }) => 1, (true, _) => 2"),
        Some(("MATCH_NON_EXHAUSTIVE", "(true | false, _)")),
    );
    check(
        &guarded_pair("(true, _) | (false, _) if test({ return 7 }) => 1, (true, _) => 2"),
        Some(("MATCH_NON_EXHAUSTIVE", "(true, _) | (false, _)")),
    );
}

#[test]
fn only_a_stopping_guard_can_close_flow_through_a_complete_tuple_test() {
    for arms in [
        "(true | false, _) if test({ return 7 }) => 1, _ => 2",
        "p @ (true | false, _) if test({ return 7 }) => 1, _ => false",
        "(true, _) => 0, (true | false, _) if test({ return 7 }) => 1, _ => false",
        "(true | false, _) | (_, true) if test({ return 7 }) => 1, _ => false",
        "(true, _) | (false, _) if test({ return 7 }) => 1, _ => false",
        "(true, _) => 0, (true, _) | (false, _) if test({ return 7 }) => 1, _ => false",
        "(true | false, _) => 0, (true | false, _) | (_, true) if test({ return 7 }) => 1, _ => false",
        "(true | false, _) => 0, (_, true) | (true | false, _) if test({ return 7 }) => 1, _ => false",
        "_ | (true, _) if test({ return 7 }) => 1, _ => false",
    ] {
        check(&guarded_pair(arms), None);
    }
    check(
        &guarded_pair("(true | false, _) if flag => 1, _ => false"),
        Some(("MATCH_ARM_TYPE_MISMATCH", "false")),
    );
    check(
        &guarded_pair("(true, _) | (false, _) if flag => 1, _ => false"),
        Some(("MATCH_ARM_TYPE_MISMATCH", "false")),
    );
    for arms in [
        "(true, _) | (_, false) if test({ return 7 }) => 1, _ => false",
        "(true, _) if test({ return 7 }) => 1, (false, _) if test({ return 8 }) => 2, _ => false",
    ] {
        assert_eq!(
            attempt(&guarded_pair(arms)).disposition(),
            CompileDisposition::Unsupported,
            "{arms}"
        );
    }
    check(
        &guarded_pair("(true | false, _) if test({ return 7 }) => 1, _ if 17 => 2, _ => 3"),
        Some(("MATCH_GUARD_TYPE_MISMATCH", "17")),
    );
    check(
        &guarded_pair(
            "(true | false, _) => 0, (true | false, _) if test({ return 7 }) => 1, _ => 2",
        ),
        Some(("MATCH_UNREACHABLE_ARM", "(true | false, _)")),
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
fn tuple_inhabitance_demands_follow_the_proof() {
    use eglur_driver::{
        CompileAttempt, CompileDisposition, ProgramMode, SupportProfile, SupportProfileId,
        TrustedCatalog,
    };
    use eglur_sema::{CompileCapability, DemandDisposition, TypecheckCapability};
    let cap = CompileCapability::Typecheck(TypecheckCapability::AnalyzeInhabitance);
    let full = SupportProfile::semantic_core_v1();
    let reduced = SupportProfile::compile_only(
        full.schema(),
        SupportProfileId::new("tuple-coverage").unwrap(),
        full.compile_capabilities().filter(|c| *c != cap),
    )
    .unwrap();
    let catalog = TrustedCatalog::first_slice().unwrap();
    let verify = |source: &str, profile: &SupportProfile, demand, expected| {
        let mut session = super::session(source);
        let analysis = session
            .resolve_for(ProgramMode::Executable, profile, Some(&catalog))
            .unwrap();
        let actual = analysis
            .trace()
            .entries()
            .iter()
            .find(|entry| entry.capability() == cap)
            .map(|entry| entry.disposition());
        assert_eq!(actual, demand, "{source}");
        let attempt = CompileAttempt::finalize(session.seal(None).unwrap(), None).unwrap();
        assert_eq!(
            attempt.disposition(),
            expected,
            "{source}: {}",
            attempt.render_human()
        );
    };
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
        verify(
            &source,
            &reduced,
            (expected == CompileDisposition::Unsupported).then_some(DemandDisposition::Missing),
            expected,
        );
    }
    for ty in ["(Bool, Bool)", "(Bool, Never)"] {
        for arms in [
            "(true | false, _) => 1",
            "(true, _) | (false, _) => 1",
            "(true, ..) => 1, (false, ..) => 2",
        ] {
            for profile in [&full, &reduced] {
                verify(
                    &pick(ty, arms),
                    profile,
                    None,
                    CompileDisposition::Succeeded,
                );
            }
        }
    }
    let tag = |third: &str, ty: &str, arms: &str| {
        format!("enum Tag {{ A\nB\n{third} }}\n{}", pick(ty, arms))
    };
    let pair = "(Tag, Bool)";
    let stopped = |arms: &str| {
        format!(
            "fn test(x: i64) -> Bool = false\n{}",
            tag("Dead(Never)", pair, arms)
        )
    };
    let needs_inhabitance = |source: &str| {
        verify(
            source,
            &full,
            Some(DemandDisposition::Satisfied),
            CompileDisposition::Succeeded,
        );
        verify(
            source,
            &reduced,
            Some(DemandDisposition::Missing),
            CompileDisposition::Unsupported,
        );
    };
    for arms in [
        "(Tag::A | Tag::B, _) if test({ return 7 }) => 1, _ => false",
        "(Tag::A, _) | (Tag::B, _) if test({ return 7 }) => 1, _ => false",
        "(Tag::A | Tag::B, _) if test({ return 7 }) => 1, _ if test({ return 8 }) => 2, _ => false",
        "(Tag::A | Tag::B, _) => 0, (Tag::A | Tag::B, _) | (_, true) if test({ return 7 }) => 1, _ => false",
        "(Tag::A | Tag::B, true) | (Tag::A | Tag::B, false) if test({ return 7 }) => 1, _ => false",
    ] {
        needs_inhabitance(&stopped(arms));
    }
    // Even if the first field is complete, the guard still misses false.
    for pattern in [
        "(Tag::A | Tag::B, true)",
        "(Tag::A | Tag::B, true) | (Tag::A | Tag::B, true)",
        "(Tag::A, true) | (Tag::B, true)",
    ] {
        let source = stopped(&format!(
            "{pattern} if test({{ return 7 }}) => 1, _ => false"
        ));
        for profile in [&full, &reduced] {
            verify(&source, profile, None, CompileDisposition::Unsupported);
        }
    }
    let payload = |more: &str| {
        let arms = format!(
            "(Ok(Tag::A | Tag::B) | Err(true), _){more} if test({{ return 7 }}) => 1, _ => false"
        );
        format!(
            "fn test(x: i64) -> Bool = false\n{}",
            tag("Dead(Never)", "(Res[Tag, Bool], Bool)", &arms)
        )
    };
    for profile in [&full, &reduced] {
        verify(&payload(""), profile, None, CompileDisposition::Unsupported);
    }
    needs_inhabitance(&payload(" | (Err(false), _)"));
    for (field, pattern) in [
        ("Single", "(Single::Only, _)"),
        ("Opt[Never]", "(None, _)"),
        ("Res[Bool, Never]", "(Ok(true) | Ok(false), _)"),
        ("Res[Bool, Never]", "(Ok(true), _) | (Ok(false), _)"),
    ] {
        let source = |guard: &str, fallback: &str| {
            let arms = format!("{pattern} if {guard} => 1, _ => {fallback}");
            format!(
                "enum Single {{ Only }}\nfn test(n: i64) -> Bool = false\n{}",
                pick(&format!("({field}, Bool)"), &arms),
            )
        };
        for fallback in ["2", "false"] {
            needs_inhabitance(&source("test({ return 7 })", fallback));
        }
        check(
            &source("flag", "false"),
            Some(("MATCH_ARM_TYPE_MISMATCH", "false")),
        );
        for profile in [&full, &reduced] {
            verify(
                &source("flag", "2"),
                profile,
                None,
                CompileDisposition::Succeeded,
            );
        }
    }
    for profile in [&full, &reduced] {
        for arms in [
            "(_, true | false) if test({ return 7 }) => 1, _ => false",
            "(Tag::A | Tag::B, _) | (_, true | false) if test({ return 7 }) => 1, _ => false",
            "(_, true | false) | (Tag::A | Tag::B, _) if test({ return 7 }) => 1, _ => false",
            "(Tag::A | Tag::B, _) | (_, true) | (_, false) if test({ return 7 }) => 1, _ => false",
            "(_, false) | (_, true) | (Tag::A | Tag::B, _) if test({ return 7 }) => 1, _ => false",
        ] {
            verify(&stopped(arms), profile, None, CompileDisposition::Succeeded);
        }
    }
    for third in ["Dead(Never)", "C"] {
        for arms in [
            "(Tag::A | Tag::B, _) => 1, _ => 2",
            "(Tag::A, _) | (Tag::B, _) => 1, _ => 2",
            "(Tag::A | Tag::B, _) if flag => 1, _ => 2",
            "(Tag::A, _) | (Tag::B, _) if flag => 1, _ => 2",
            "(Tag::A | Tag::B, true) => 1, (_, true) => 2, (_, false) => 3",
            "(Tag::A, _) => 1, (Tag::B, _) => 2, (_, true) => 3, (_, false) => 4",
            "(Tag::A | Tag::B, _) => 1, (_, true | false) => 2",
            "(_, true | false) => 2, (Tag::A | Tag::B, _) => 1",
        ] {
            for profile in [&full, &reduced] {
                verify(
                    &tag(third, pair, arms),
                    profile,
                    None,
                    CompileDisposition::Succeeded,
                );
            }
        }
    }
    for (ty, pattern) in [
        (pair, "(Tag::A | Tag::B, _)"),
        ("((Tag, Bool), Bool)", "((Tag::A | Tag::B, _), _)"),
        (pair, "(Tag::A | Tag::B, true | false)"),
        (
            "((Res[Bool, Never], Bool), Bool)",
            "((Ok(true) | Ok(false), _), _)",
        ),
        (
            "(Res[Tag, Bool], Bool)",
            "(Ok(Tag::A | Tag::B) | Err(true), _) | (Err(false), _)",
        ),
    ] {
        let source = tag("Dead(Never)", ty, &format!("{pattern} => 1"));
        needs_inhabitance(&source);
        for profile in [&full, &reduced] {
            let fallback = tag("Dead(Never)", ty, &format!("{pattern} => 1, _ => 2"));
            verify(&fallback, profile, None, CompileDisposition::Succeeded);
        }
    }
    for arms in [
        "((true | false, _) | (_, Tag::A | Tag::B), _) => 1",
        "((_, Tag::A | Tag::B) | (true | false, _), _) => 1",
    ] {
        let source = tag("Dead(Never)", "((Bool, Tag), Bool)", arms);
        for profile in [&full, &reduced] {
            verify(&source, profile, None, CompileDisposition::Succeeded);
        }
    }
    for arms in [
        "((Tag::A | Tag::B, true) | (_, true), _) => 1",
        "((_, true) | (Tag::A | Tag::B, true), _) => 1",
    ] {
        let source = tag("Dead(Never)", "((Tag, Bool), Bool)", arms);
        for profile in [&full, &reduced] {
            verify(&source, profile, None, CompileDisposition::Unsupported);
        }
    }
    let live = |arms| tag("C", pair, arms);
    let gap = live("(Tag::A | Tag::B, _) => 1");
    verify(
        &gap,
        &full,
        Some(DemandDisposition::Satisfied),
        CompileDisposition::Rejected,
    );
    verify(
        &gap,
        &reduced,
        Some(DemandDisposition::Missing),
        CompileDisposition::Unsupported,
    );
    check(&gap, Some(("MATCH_NON_EXHAUSTIVE", "(Tag::A | Tag::B, _)")));
    check(&live("(Tag::A | Tag::B, _) => 1, (Tag::C, _) => 2"), None);
    let mixed = live("(Tag::A | Tag::B, _) => 1, (_, true) => 2");
    assert_eq!(
        attempt(&mixed).disposition(),
        CompileDisposition::Unsupported
    );
}

#[test]
fn invalid_guard_precedes_impossible_tuple_variant() {
    check(
        &pick("(Bool, Opt[Never])", "(_, Some(_)) if 17 => 1, _ => 2"),
        Some(("MATCH_GUARD_TYPE_MISMATCH", "17")),
    );
}
