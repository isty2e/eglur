use super::session;
use eglur_driver::{CompileAttempt, ProgramMode, SupportProfile, ToolLimit, TrustedCatalog};

const GUARD: &str = "OWNERSHIP_GUARD_CONSUME_FORBIDDEN";
const GAP: &str = "MATCH_NON_EXHAUSTIVE";
const DEAD: &str = "MATCH_UNREACHABLE_ARM";

fn attempt(body: &str, limit: Option<ToolLimit>) -> (String, CompileAttempt) {
    let source = format!(
        "fn take(v: Own[i64]) -> Bool {{ drop_own move v\nreturn true }}\n{body}\nfn main!() -> Unit = ()\n"
    );
    let mut session = session(&source);
    let catalog = TrustedCatalog::first_slice().unwrap();
    session
        .resolve_for(
            ProgramMode::Executable,
            &SupportProfile::semantic_core_v1(),
            Some(&catalog),
        )
        .unwrap();
    (
        source,
        CompileAttempt::finalize(session.seal(None).unwrap(), limit).unwrap(),
    )
}

fn diagnostics(body: &str) -> Vec<(String, String)> {
    let (source, attempt) = attempt(body, None);
    let CompileAttempt::Rejected(rejected) = attempt else {
        panic!("expected rejection: {:?}", attempt.disposition());
    };
    rejected
        .errors()
        .diagnostics()
        .iter()
        .map(|d| {
            let span = d.primary_span().as_source().unwrap().file_span().range();
            (
                d.code().as_str().to_owned(),
                source[span.start().as_usize()..span.end().as_usize()]
                    .trim()
                    .to_owned(),
            )
        })
        .collect()
}

#[test]
fn ordinary_residual_matches_balance_ownership_only_on_possible_paths() {
    let only = "None => { drop_own move r }";
    let body =
        |arms: &str| format!("fn f(x: Opt[Never], r: Own[i64]) -> Unit = match x {{ {arms} }}");
    assert!(matches!(
        attempt(&body(only), None).1,
        CompileAttempt::Succeeded(_)
    ));
    assert_eq!(
        diagnostics(&body(&format!("Some(_) => (), {only}"))),
        [(DEAD.into(), "Some(_)".into())]
    );
}

#[test]
fn written_ownership_precedes_only_its_match_coverage() {
    for earlier in ["", "Some(x) => { drop_own move x\nyield 0 },"] {
        for (guard, expected, site) in [
            (
                "true",
                if earlier.is_empty() { GAP } else { DEAD },
                "Some(x)",
            ),
            ("take(x)", GUARD, "x"),
            ("take(move x)", GUARD, "move x"),
        ] {
            let source = format!(
                "fn f(r: Opt[Own[i64]]) -> i64 = match move r {{ {earlier}\n\
                 Some(x) if {guard} => {{ drop_own move x\nyield 1 }} }}"
            );
            assert_eq!(
                diagnostics(&source),
                [(expected.into(), site.into())],
                "{source}"
            );
        }
    }
}

#[test]
fn duplicate_integer_payloads_do_not_mask_consumption_in_a_guard() {
    for (guard, code, site) in [
        ("true", DEAD, "Err(1_0)"),
        ("take(move x)", GUARD, "move x"),
    ] {
        let source = format!(
            "fn f(r: Res[Own[i64], i64]) -> i64 = match move r {{\n\
             Err(10) => 0, Err(1_0) => 1,\n\
             Ok(x) if {guard} => {{ drop_own move x\nyield 2 }},\n\
             Ok(x) => {{ drop_own move x\nyield 3 }}, Err(_) => 4 }}"
        );
        assert_eq!(diagnostics(&source), [(code.into(), site.into())]);
    }
}

#[test]
fn shadowed_enum_arm_preserves_nested_carrier_validation() {
    for (guard, code, site) in [("true", GAP, "Some(v)"), ("take(move v)", GUARD, "move v")] {
        let source = format!(
            "enum Tag {{ Byte(u8)\nEnd }}\n\
             fn f(tag: Tag, r: Opt[Own[i64]]) -> i64 = match tag {{\n\
             Tag::Byte(0) => {{ drop_own move r\nyield 0 }},\n\
             Tag::Byte(0) => match move r {{ Some(v) if {guard} => {{ drop_own move v\nyield 1 }} }},\n\
             _ => {{ drop_own move r\nyield 2 }} }}"
        );
        assert_eq!(diagnostics(&source), [(code.into(), site.into())]);
    }
}

#[test]
fn only_reachable_enum_arms_must_balance_outer_ownership() {
    let choose = |guard: &str| {
        format!(
            "enum Tag {{ Byte(u8)\nEnd }}\n\
         fn f(tag: Tag, r: Own[i64], flag: Bool) -> Unit = match tag {{\n\
         Tag::Byte(0){guard} => {{ drop_own move r }}, Tag::Byte(0_0) => (),\n\
         _ => {{ drop_own move r }} }}"
        )
    };
    assert_eq!(
        diagnostics(&choose("")),
        [(DEAD.into(), "Tag::Byte(0_0)".into())]
    );
    let guarded = diagnostics(&choose(" if flag"));
    assert_eq!(
        guarded.iter().map(|d| d.0.as_str()).collect::<Vec<_>>(),
        ["OWNERSHIP_PATH_UNBALANCED"]
    );
}

#[test]
fn an_advisory_shadow_cannot_discharge_an_outer_owner() {
    let source = "enum Tag { Pair(Bool, Bool)\nEnd }\n\
        fn f(tag: Tag, r: Own[i64]) -> Unit = match tag {\n\
        Tag::Pair(true, _) => { drop_own move r },\n\
        Tag::Pair(true, false) => (),\n\
        _ => { drop_own move r } }";
    let (_, attempt) = attempt(source, None);
    let CompileAttempt::Rejected(rejected) = attempt else {
        panic!("a warning must not exempt the second result from ownership checks")
    };
    assert_eq!(
        rejected.errors().first_error().code().as_str(),
        "OWNERSHIP_PATH_UNBALANCED"
    );
}

#[test]
fn exhaustive_source_enum_checks_ownership_on_each_live_arm() {
    let source = |end: &str| {
        format!(
            "enum Tag {{ Byte(u8)\nEnd }}\nfn f(x: Tag, r: Own[i64]) -> Unit = match x {{ Tag::Byte(_) => {{ drop_own move r }}, Tag::End => {end} }}"
        )
    };
    assert!(matches!(
        attempt(&source("{ drop_own move r }"), None).1,
        CompileAttempt::Succeeded(_)
    ));
    let failures = diagnostics(&source("()"));
    assert_eq!(
        failures.iter().map(|d| d.0.as_str()).collect::<Vec<_>>(),
        ["OWNERSHIP_PATH_UNBALANCED"]
    );
}

#[test]
fn nested_result_paths_must_each_discharge_the_outer_owner() {
    let source = |failure: &str| {
        format!(
            "fn f(x: Opt[Res[i64, i64]], r: Own[i64]) -> Unit = match x {{\n\
         Some(Ok(_)) => {{ drop_own move r }}, Some(Err(_)) => {failure}, None => {{ drop_own move r }} }}"
        )
    };
    assert!(matches!(
        attempt(&source("{ drop_own move r }"), None).1,
        CompileAttempt::Succeeded(_)
    ));
    let failures = diagnostics(&source("()"));
    assert_eq!(
        failures.iter().map(|d| d.0.as_str()).collect::<Vec<_>>(),
        ["OWNERSHIP_PATH_UNBALANCED"]
    );
}

#[test]
fn nested_option_paths_do_not_share_outer_ownership_consumption() {
    let source = |empty: &str| {
        format!(
            "fn f(x: Opt[Opt[i64]], r: Own[i64]) -> Unit = match x {{\n\
         None => {{ drop_own move r }}, Some(Some(_)) => {{ drop_own move r }}, Some(None) => {empty} }}"
        )
    };
    assert!(matches!(
        attempt(&source("{ drop_own move r }"), None).1,
        CompileAttempt::Succeeded(_)
    ));
    let failures = diagnostics(&source("()"));
    assert_eq!(
        failures.iter().map(|d| d.0.as_str()).collect::<Vec<_>>(),
        ["OWNERSHIP_PATH_UNBALANCED"]
    );

    // The guard consumes r only on Some(Some(_)); the two outer roles cannot express its fallthrough.
    for empty in ["2", "{ drop_own move r\nyield 2 }"] {
        let guarded = format!(
            "fn f(x: Opt[Opt[i64]], r: Own[i64], flag: Bool) -> i64 = match x {{\n\
            Some(Some(_)) if {{ drop_own move r\nyield flag }} => 1, Some(None) => {empty},\n\
            Some(Some(_)) => 4, None => {{ drop_own move r\nyield 3 }} }}"
        );
        assert!(matches!(
            attempt(&guarded, None).1,
            CompileAttempt::Unsupported(_)
        ));
    }
}

#[test]
fn poisoned_match_value_does_not_hide_independent_sibling_roots() {
    let source = "fn f(r: Opt[Own[i64]], x: Opt[i64]) -> Unit {\n\
        let ignored = match move r { Some(v) if take(move v) => { drop_own move v\nyield 0 } }\n\
        let other = match x { None => 0 }\n}\n\
        fn sibling(n: Bool) -> i64 = n\n";
    let found = diagnostics(source);
    assert_eq!(
        found.iter().map(|d| d.0.as_str()).collect::<Vec<_>>(),
        [GUARD, GAP, "RETURN_TYPE_MISMATCH"]
    );
    assert_eq!(found[0].1, "move v");
    assert_eq!(found[1].1, "None");
}

#[test]
fn earlier_ownership_failure_remains_the_function_primary() {
    let source = "fn f(side: Own[i64], r: Opt[Own[i64]]) -> i64 {\n\
        drop_own move side\ndrop_own move side\n\
        return match move r { Some(x) if take(move x) => { drop_own move x\nyield 1 } }\n}";
    assert_eq!(
        diagnostics(source),
        [("OWNERSHIP_DOUBLE_MOVE".into(), "drop_own move side".into())]
    );
}

#[test]
fn invalid_match_results_do_not_supply_types_to_their_consumers() {
    let inner = "match move r { Some(x) if take(move x) => { drop_own move x\nyield 1 } }";
    for expression in [
        format!("expect_bool({inner})"),
        format!("match ({inner}) {{ _ => true }}"),
        format!("match flag {{ _ => {inner} }}"),
        format!("if flag {{ yield {inner} }} else {{ yield false }}"),
    ] {
        let source = format!(
            "fn expect_bool(v: Bool) -> Bool = v\nfn f(r: Opt[Own[i64]], flag: Bool) -> Bool = {expression}\n"
        );
        assert_eq!(
            diagnostics(&source),
            [(GUARD.into(), "move x".into())],
            "{source}"
        );
    }
}

#[test]
fn distinct_coverage_conflicts_share_one_ownership_primary() {
    let source = "fn f(r: Opt[Own[i64]], s: Opt[Own[i64]]) -> Unit {\n\
        let a = match move r { Some(x) if take(move x) => { drop_own move x\nyield 0 } }\n\
        let b = match move s { Some(y) if take(move y) => { drop_own move y\nyield 1 } }\n}";
    assert_eq!(diagnostics(source), [(GUARD.into(), "move x".into())]);
}

#[test]
fn unselected_call_does_not_require_a_move_from_another_argument() {
    let source = "fn check(v: Own[i64], n: i64) -> Bool = take(move v)\n\
        fn f(side: Own[i64], r: Opt[Own[i64]]) -> Bool = check(side,\n\
        match move r { Some(x) if take(move x) => { drop_own move x\nyield 1 } })";
    assert_eq!(diagnostics(source), [(GUARD.into(), "move x".into())]);
}

#[test]
fn independent_type_errors_do_not_become_ownership_assertions() {
    let make = |binding: &str, guard: &str| {
        format!(
            "fn f(r: Opt[Own[i64]]) -> Unit {{\n{binding}\n\
         let n = match move r {{ Some(x) if {guard} => {{ drop_own move x\nyield 0 }} }}\n}}"
        )
    };
    for binding in ["let wrong: Bool = 1", "let wrong = (true, false).9"] {
        let base = diagnostics(&make(binding, "true"));
        let mixed = diagnostics(&make(binding, "take(move x)"));
        assert_eq!(base.len(), 2, "{base:?}");
        assert_eq!(base[1].0, GAP);
        assert_eq!(mixed, [base[0].clone(), (GUARD.into(), "move x".into())]);
    }
}

#[test]
fn ownership_selection_preserves_an_independent_effect_error() {
    let source = "import std::io::print!\nimport std::io::TextError\n\
        fn f(r: Opt[Own[i64]]) -> i64 = match move r { Some(x) if take(move x) => { drop_own move x\nyield 0 } }\n\
        fn write() -> Res[Unit, TextError] = print!(\"bad\")\n";
    let found = diagnostics(source);
    assert_eq!(
        found.iter().map(|d| d.0.as_str()).collect::<Vec<_>>(),
        [GUARD, "EFFECT_VIOLATION"]
    );
}

#[test]
fn unavailable_body_and_tool_limit_keep_their_dispositions() {
    let valid_inputs = "fn f(r: Opt[Own[i64]]) -> i64 = match move r { Some(x) if take(move x) => { drop_own move x\nyield 0 } }";
    let (_, limited) = attempt(
        valid_inputs,
        Some(ToolLimit::new("driver.test_budget").unwrap()),
    );
    let CompileAttempt::ToolLimitExceeded(limited) = limited else {
        panic!("tool limit lost");
    };
    assert_eq!(super::diagnostic_codes(limited.diagnostics()), [GUARD]);

    let unavailable = "fn f(r: Opt[Own[i64]]) -> i64 {\nlet other = [true]\n\
        return match move r { Some(x) if take(move x) => { drop_own move x\nyield 0 } }\n}";
    let (_, result) = attempt(unavailable, None);
    let CompileAttempt::Unsupported(result) = result else {
        panic!("missing input was treated as checked");
    };
    assert_eq!(super::diagnostic_codes(result.diagnostics()), [GAP]);
}

#[test]
fn borrowed_transfers_in_written_arms_do_not_need_live_collectors() {
    let valid = "fn f(v: i64) -> Unit = match own v { p => { drop_own move p } }";
    let CompileAttempt::Unsupported(incomplete) = attempt(valid, None).1 else {
        panic!("direct ownership match needs complete flow");
    };
    assert!(
        incomplete
            .trace()
            .trace()
            .missing()
            .any(|d| d.capability().stable_key() == "typecheck.complete_ownership_flow")
    );
    let code = "OWNERSHIP_TRANSFER_FROM_BORROW";
    let dead =
        "fn f(r: &Own[i64], b: Bool, v: i64) -> Own[i64] = match b { _ => own v, false => *r }";
    assert_eq!(diagnostics(dead), [(code.into(), "*r".into())]);

    let source = "fn f(r: &Own[i64], b: Bool, stop: Opt[i64]) -> Opt[i64] {\n\
        let wrong: Bool = 1\nreturn result {\n\
        yield match b { true => match *r { p => { drop_own move p\nlet n = stop?\nyield Some(n) } } }\n}\n}";
    let found = diagnostics(source);
    assert_eq!(found.len(), 2, "{found:?}");
    assert_eq!(found[1], (code.into(), "*r".into()));

    let (_, limited) = attempt(dead, Some(ToolLimit::new("driver.test_budget").unwrap()));
    let CompileAttempt::ToolLimitExceeded(limited) = limited else {
        panic!("tool limit lost")
    };
    assert_eq!(super::diagnostic_codes(limited.diagnostics()), [code]);

    let unsupported = "fn f(r: &Own[i64]) -> Own[i64] {\nlet t = [1]\nreturn *r\n}";
    let (_, attempt) = attempt(unsupported, None);
    let CompileAttempt::Unsupported(partial) = attempt else {
        panic!("missing input lost")
    };
    assert!(super::diagnostic_codes(partial.diagnostics()).is_empty());
}
