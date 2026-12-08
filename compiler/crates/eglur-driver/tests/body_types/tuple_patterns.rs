use super::pattern_checks::{check, pick};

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
