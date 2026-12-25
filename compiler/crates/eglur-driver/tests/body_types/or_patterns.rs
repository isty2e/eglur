use super::pattern_checks::{attempt, check, pick};
use eglur_driver::CompileAttempt;

#[test]
fn an_arm_can_cover_multiple_heads_even_if_one_was_already_covered() {
    let source = "enum E { A(i64)\nB(i64)\nC(i64) }\n\
        fn f(e: E) -> i64 = match e { E::A(_) => 0, E::A(x) | E::C(x) => x, E::B(y) => y }\n\
        fn main!() -> Unit = ()";
    check(source, None);
    check(
        &source.replace("E::B(y)", "E::C(y)"),
        Some(("MATCH_UNREACHABLE_ARM", "E::C(y)")),
    );
    check(&pick("Bool", "true | false => 1"), None);
    check(
        &pick("Bool", "true | false if flag => 1"),
        Some(("MATCH_NON_EXHAUSTIVE", "true | false")),
    );
}

#[test]
fn binding_failure_uses_the_first_bad_alternative_and_canonical_name() {
    for (pat, reason, name, site) in [
        ("(a, z) | (z, _) | (_, _)", "missing_binding", "a", "(z, _)"),
        ("(_, _) | (z, alpha)", "extra_binding", "alpha", "alpha"),
        ("(z, alpha) | (alpha, z)", "binding_type", "alpha", "alpha"),
        ("(z, a) | (a, _)", "missing_binding", "z", "(a, _)"),
    ] {
        let source = pick("(i64, Bool)", &format!("{pat} => 0"));
        check(&source, Some(("MATCH_BINDING_MISMATCH", site)));
        let CompileAttempt::Rejected(rejected) = attempt(&source) else {
            unreachable!()
        };
        let diagnostic = rejected.errors().first_error();
        let data = diagnostic.data();
        assert_eq!(data.get("reason"), Some(&reason.into()));
        assert_eq!(data.get("binding"), Some(&name.into()));
        if reason == "binding_type" {
            assert_eq!(data.get("left_type"), Some(&"Bool".into()));
            assert_eq!(data.get("right_type"), Some(&"i64".into()));
        }
    }
}

#[test]
fn duplicates_are_path_local_and_take_priority_over_binding_mismatches() {
    for pattern in ["(x | x, x)", "(_ | x, x)", "(x, _ | x)"] {
        let source = pick("(Bool, Bool)", &format!("{pattern} => 1"));
        check(&source, Some(("PATTERN_DUPLICATE_BINDING", "x")));
    }
    check(
        &pick("(Bool, Bool)", "(x, x) | (x,) => 0"),
        Some(("PATTERN_ARITY_MISMATCH", "(x,)")),
    );
    check(&pick("(Bool, Bool)", "(x | x, y | y) => 0"), None);
    check(
        &pick("(Bool, Bool)", "(x | y, y | x) => 0"),
        Some(("PATTERN_DUPLICATE_BINDING", "x")),
    );
}

#[test]
fn field_alternatives_preserve_closed_domains_and_ordered_guards() {
    check(
        &pick("Opt[Bool]", "Some(true | false) => 1, None => 0"),
        None,
    );
    check(
        &pick(
            "Opt[Bool]",
            "Some(true | false) => 1, Some(_) => 2, None => 0",
        ),
        Some(("MATCH_UNREACHABLE_ARM", "Some(_)")),
    );
    check(&pick("(Bool, Bool)", "(true, x) | (false, x) => 0"), None);
    check(
        &pick(
            "Opt[Bool]",
            "Some(true | true) => 1, Some(false) => 2, None => 0",
        ),
        None,
    );
    check(
        &pick("(Bool, Bool)", "(x | x, true) => 1, (_, true) => 2, _ => 3"),
        Some(("MATCH_UNREACHABLE_ARM", "(_, true)")),
    );
    check(
        &pick("(Bool, Bool)", "(true, _) => 1, (true, y | y) => 2, _ => 3"),
        Some(("MATCH_UNREACHABLE_ARM", "(true, y | y)")),
    );
    check(&pick("Opt[Bool]", "Some(x | x) if x => 1, _ => 0"), None);
    check(
        &pick("Opt[Bool]", "Some(inner | inner) if inner => 1, _ => inner"),
        Some(("NAME_NOT_FOUND", "inner")),
    );
}

#[test]
fn regrouping_one_field_preserves_coverage() {
    for alternatives in [
        "(None | Some(true)) | Some(false)",
        "None | (Some(true) | Some(false))",
    ] {
        check(
            &pick("(Opt[Bool], i64)", &format!("({alternatives}, n) => n")),
            None,
        );
        check(
            &pick(
                "Opt[Opt[Bool]]",
                &format!("Some({alternatives}) => 1, None => 0"),
            ),
            None,
        );
    }

    check(
        &pick(
            "(Opt[Bool], Opt[Bool])",
            "((Some(true | true) | None) | Some(false), Some(false) | (None | Some(true))) => 1",
        ),
        None,
    );

    let missing = "((None | Some(true)) | None, n)";
    check(
        &pick("(Opt[Bool], i64)", &format!("{missing} => n")),
        Some(("MATCH_NON_EXHAUSTIVE", missing)),
    );
}

#[test]
fn regrouping_compares_tests_without_flattening_binding_diagnostics() {
    let repeated = "Some(0 | (1 | 2))";
    check(
        &pick(
            "Opt[u8]",
            &format!("Some(n @ (0 | 1) | n @ 2) => 1, {repeated} if flag => 2, _ => 3"),
        ),
        Some(("MATCH_UNREACHABLE_ARM", repeated)),
    );
    check(
        &pick(
            "Opt[u8]",
            "Some(0 | 1 | 2) => 1, Some(0 | (1 | 3)) => 2, _ => 3",
        ),
        None,
    );
    check(
        &pick("Opt[u8]", "Some(n | (0 | 1)) => 1, _ => 2"),
        Some(("MATCH_BINDING_MISMATCH", "(0 | 1)")),
    );
}

#[test]
fn regrouping_a_stopped_field_does_not_add_a_result_edge() {
    check(
        "fn test(n: i64) -> Bool = true\n\
         fn f(p: Opt[u8]) -> i64 = match p {\n\
         Some(0 | 1 | 2) if test({ return 4 }) => 1,\n\
         Some((0 | 1) | 2) => true, _ => 3 }\n\
         fn main!() -> Unit = ()",
        None,
    );
}

#[test]
fn many_independent_choices_do_not_require_enumerating_complete_paths() {
    let fields = (0..64)
        .map(|i| format!("b{i} | b{i}"))
        .collect::<Vec<_>>()
        .join(", ");
    let ty = format!("({})", vec!["Bool"; 64].join(", "));
    check(&pick(&ty, &format!("({fields}) if b63 => 1, _ => 0")), None);
}
