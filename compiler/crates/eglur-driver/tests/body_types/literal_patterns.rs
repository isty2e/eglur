use super::pattern_checks::{attempt, check, pick};
use super::session;
use eglur_driver::{CompileAttempt, ProgramMode, SupportProfile, TrustedCatalog};

const UNREACHABLE: &str = "MATCH_UNREACHABLE_ARM";

fn program(ty: &str, value: &str, arms: &str) -> String {
    format!("fn main!() -> Unit {{ let x: {ty} = {value}\n_ = match x {{ {arms}, _ => 0 }} }}\n")
}

#[test]
fn shadowed_literal_values_do_not_contribute_a_result_type() {
    for (ty, first, same) in [
        ("Bool", "true", "true"),
        ("Str", r#""a""#, r#""\u{61}""#),
        ("Opt[Bool]", "Some(true)", "Some(true)"),
        ("Res[i64, Union[Bool, Str]]", "Err(true)", "Err(true)"),
        (
            "Res[i64, Union[Bool, Str]]",
            r#"Err("a")"#,
            r#"Err("\u{61}")"#,
        ),
        ("Res[i64, Union[i64, Str]]", "Err(0)", "Err(0_0)"),
    ] {
        for guard in ["", " if flag"] {
            let arms = format!("{first} => 1, {same}{guard} => false, _ => 3");
            check(&pick(ty, &arms), Some((UNREACHABLE, same)));
        }
        let guarded = format!("{first} if flag => 1, {same} => 2, _ => 3");
        check(&pick(ty, &guarded), None);
    }
}

#[test]
fn bool_is_exhausted_only_in_its_own_domain_and_strings_always_have_more_values() {
    for (ty, arms) in [
        ("Bool", "true => 1, false => 2"),
        ("Opt[Bool]", "Some(false) => 1, Some(true) => 2, None => 3"),
        ("Res[Bool, Bool]", "Ok(true) => 1, Err(false) => 2, _ => 3"),
        (
            "Res[i64, Union[Bool, Str]]",
            "Ok(_) => 0, Err(true) => 1, Err(false) => 2, Err(_) => 3",
        ),
        ("Str", r#""\u{e9}" => 1, "e\u{301}" => 2, _ => 3"#),
    ] {
        check(&pick(ty, arms), None);
    }

    for (ty, arms, code, primary) in [
        ("Bool", "true => 1", "MATCH_NON_EXHAUSTIVE", "true"),
        (
            "Bool",
            "false => 1, true if flag => 2",
            "MATCH_NON_EXHAUSTIVE",
            "false",
        ),
        (
            "Bool",
            "true => 1, false => 2, _ => false",
            UNREACHABLE,
            "_",
        ),
        (
            "Opt[Bool]",
            "Some(true) => 1, Some(false) => 2",
            "MATCH_NON_EXHAUSTIVE",
            "Some(true)",
        ),
        (
            "Opt[Bool]",
            "Some(true) => 1, Some(false) => 2, Some(_) => false, None => 3",
            UNREACHABLE,
            "Some(_)",
        ),
        (
            "Str",
            r#""a" => 1, "b" => 2"#,
            "MATCH_NON_EXHAUSTIVE",
            r#""a""#,
        ),
        (
            "Bool",
            "true => 1, true => (1).0, _ => 2",
            "TUPLE_PROJECTION_NON_TUPLE",
            "(1).0",
        ),
    ] {
        check(&pick(ty, arms), Some((code, primary)));
    }
}

#[test]
fn rejects_the_later_arm_in_the_conformance_fixtures() {
    let suite: serde_yaml::Value = serde_yaml::from_str(include_str!(
        "../../../../../tests/conformance/core/conditionals.yaml"
    ))
    .unwrap();
    let cases = suite["tests"].as_sequence().unwrap();
    for (id, pattern) in [
        ("CFL-duplicate-literal-match-arm-is-compile-error", "1"),
        (
            "CFL-repeated-product-pattern-is-unreachable",
            "Tag::Pair(true, _)",
        ),
    ] {
        let case = cases
            .iter()
            .find(|case| case["id"].as_str() == Some(id))
            .unwrap();
        check(case["code"].as_str().unwrap(), Some((UNREACHABLE, pattern)));
    }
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

fn ordered(ty: &str, input: &str, arms: &str) -> String {
    format!(
        "fn test(n: i64) -> Bool = true\nfn n() -> i64 = 2\n\
         fn choose(x: {ty}) -> i64 = match x {{ {arms} }}\n\
         fn main!() -> Unit {{ _ = choose({input}) }}\n"
    )
}

#[test]
fn stopped_integer_guards_remove_only_the_equal_head_from_result_typing() {
    for (ty, input, first, stopped, same, other) in [
        ("u64", "10", "2", "1_0", "10", "11"),
        (
            "Opt[i64]",
            "Some(10)",
            "None",
            "Some(1_0)",
            "Some(10)",
            "Some(11)",
        ),
        (
            "Res[i64, i64]",
            "Ok(10)",
            "Err(2)",
            "Ok(1_0)",
            "Ok(10)",
            "Err(10)",
        ),
    ] {
        for (later, expected) in [
            (same, None),
            (other, Some(("MATCH_ARM_TYPE_MISMATCH", "false"))),
        ] {
            let arms = format!(
                "{first} => n(), {stopped} if test({{ return 7 }}) => n(), {later} => false, _ => n()"
            );
            check(&ordered(ty, input, &arms), expected);
        }
    }

    let arms = "Some(2) => n(), Some(0) if test({ return 7 }) => n(), None => false, _ => n()";
    check(
        &ordered("Opt[i64]", "None", arms),
        Some(("MATCH_ARM_TYPE_MISMATCH", "false")),
    );
}

#[test]
fn stopped_integer_guards_preserve_written_validation_and_unconditional_coverage() {
    for (arms, code, site) in [
        (
            "None => n(), Some(0) if test({ return 7 }) => n()",
            "MATCH_NON_EXHAUSTIVE",
            "None",
        ),
        (
            "None => n(), Some(0) if test({ return 7 }) => n(), Some(0) if 123 => n(), _ => n()",
            "MATCH_GUARD_TYPE_MISMATCH",
            "123",
        ),
        (
            "None => n(), Some(0) if test({ return 7 }) => n(), Some(0) => n().0, _ => n()",
            "TUPLE_PROJECTION_NON_TUPLE",
            "n().0",
        ),
        (
            "None => n(), Some(0) if test(7) => n(), Some(0) => false, _ => n()",
            "MATCH_ARM_TYPE_MISMATCH",
            "false",
        ),
    ] {
        check(&ordered("Opt[i64]", "Some(0)", arms), Some((code, site)));
    }
}

#[test]
fn wildcard_result_changes_only_when_the_last_integer_can_no_longer_reach_it() {
    use std::fmt::Write;

    for (count, expected) in [
        (255, Some(("MATCH_ARM_TYPE_MISMATCH", "false"))),
        (256, None),
    ] {
        let mut arms = String::from("None => n(), ");
        for value in 0..count {
            let guard = if value % 2 == 0 {
                " if test({ return 7 })"
            } else {
                ""
            };
            write!(arms, "Some({value}){guard} => n(), ").unwrap();
        }
        arms.push_str("Some(0) if test({ return 7 }) => n(), Some(_) => false");
        check(&ordered("Opt[u8]", "Some(0)", &arms), expected);
    }
}

fn finite_match(ty: &str, prefix: &str, heads: impl Iterator<Item = String>, tail: &str) -> String {
    use std::fmt::Write;

    let mut source = format!("fn pick(x: {ty}) -> i64 = match x {{ {prefix}");
    for head in heads {
        write!(source, "{head} => 42, ").unwrap();
    }
    write!(source, "{tail} }}\nfn main!() -> Unit = ()\n").unwrap();
    source
}

const TAG: &str = "enum Tag { Byte(u8)\nOther(u8)\nEnd }\n";

#[test]
fn stopped_enum_guards_exclude_only_the_matched_inputs() {
    for (head, later, reachable) in [
        ("Tag::Byte(_)", "Tag::Byte(0)", false),
        ("Tag::Byte(0)", "Tag::Byte(0_0)", false),
        ("Tag::Byte(0)", "Tag::Byte(1)", true),
        ("Tag::Byte(0)", "Tag::Other(0)", true),
        ("Tag::Byte(_)", "Tag::Other(_)", true),
    ] {
        let arms = format!(
            "Tag::End => n(), {head} if test({{ return 7 }}) => n(), {later} => false, _ => n()"
        );
        check(
            &format!("{TAG}{}", ordered("Tag", "Tag::End", &arms)),
            reachable.then_some(("MATCH_ARM_TYPE_MISMATCH", "false")),
        );
    }
}

#[test]
fn stopped_enum_guards_affect_fallback_entry_but_not_coverage_or_validation() {
    let source = |tail: &str| {
        let arms =
            format!("Tag::End => n(), Tag::Bit(true) if test({{ return 7 }}) => n(), {tail}");
        format!(
            "enum Tag {{ Bit(Bool)\nEnd\nDead(Never) }}\n{}",
            ordered("Tag", "Tag::Bit(test(0))", &arms)
        )
    };
    check(&source("Tag::Bit(false) => n(), _ => false"), None);
    check(
        &source("_ => false"),
        Some(("MATCH_ARM_TYPE_MISMATCH", "false")),
    );
    check(
        &source("Tag::Bit(false) => n()"),
        Some(("MATCH_NON_EXHAUSTIVE", "Tag::End")),
    );
    check(
        &source("Tag::Bit(true) => n().0, _ => n()"),
        Some(("TUPLE_PROJECTION_NON_TUPLE", "n().0")),
    );
    check(
        &source("Tag::Bit(true) => n(), Tag::Bit(true) => n(), _ => n()"),
        Some((UNREACHABLE, "Tag::Bit(true)")),
    );
}

#[test]
fn stopped_enum_guards_combine_with_earlier_and_later_literal_arms() {
    let stopped = "Tag::Bit(true) if test({ return 7 }) => n()";
    let ordinary = "Tag::Bit(false) => n()";
    let other_stop = "Tag::Bit(false) if test({ return 8 }) => n()";
    for (first, second, fallback) in [
        (ordinary, stopped, false),
        (stopped, ordinary, false),
        (stopped, other_stop, false),
        (ordinary, "Tag::Bit(true) if test(7) => n()", true),
    ] {
        let arms = format!("{first}, {second}, Tag::End => n(), _ => false");
        let source = format!(
            "enum Tag {{ Bit(Bool)\nEnd }}\n{}",
            ordered("Tag", "Tag::End", &arms)
        );
        check(
            &source,
            fallback.then_some(("MATCH_ARM_TYPE_MISMATCH", "false")),
        );
    }
}

#[test]
fn stopped_enum_guards_keep_uncertain_overlap_local_to_the_variant() {
    let source = |arms: &str| {
        format!(
            "enum Tag {{ Pair(Bool, Bool)\nEnd }}\n{}",
            ordered("Tag", "Tag::End", arms)
        )
    };
    let guard = "Tag::Pair(true, _) if test({ return 7 }) => n()";
    check(
        &source(&format!("{guard}, Tag::Pair(true, _) => false, _ => n()")),
        None,
    );
    check(
        &source(&format!("{guard}, Tag::End => n(), _ => false")),
        Some(("MATCH_ARM_TYPE_MISMATCH", "false")),
    );
    let mixed = "Tag::Pair(true, _) => n(), Tag::Pair(_, true) => n(), \
                 Tag::Pair(false, false) if test({ return 7 }) => n()";
    check(&source(&format!("{mixed}, _ => n()")), None);
    let unknown = attempt(&source(&format!("{mixed}, Tag::End => n(), _ => false")));
    assert!(
        matches!(unknown, CompileAttempt::Unsupported(_)),
        "{}",
        unknown.render_human()
    );
}

#[test]
fn closed_source_enum_coverage_distinguishes_missing_and_guarded_variants() {
    let source = |arms: &str| {
        format!(
            "enum Tag {{ Byte(u8)\nEnd }}\ntype Alias = Tag\n{}",
            pick("Alias", arms)
        )
    };
    for arms in [
        "Tag::Byte(_) => 1, Tag::End => 2",
        "Tag::End => 2, Tag::Byte(b) => 1",
        "Tag::Byte(_) => 1, _ => 2",
    ] {
        check(&source(arms), None);
    }
    for tail in ["", ", Tag::End if flag => 2", ", Tag::End if true => 2"] {
        check(
            &source(&format!("Tag::Byte(_) => 1{tail}")),
            Some(("MATCH_NON_EXHAUSTIVE", "Tag::Byte(_)")),
        );
    }
    check(
        &source("Tag::Byte(_) => 1, Tag::End => 2, _ => false"),
        Some((UNREACHABLE, "_")),
    );
    check(
        &source("Tag::End => 2, Tag::Byte(256) => 1"),
        Some(("INT_OVERFLOW", "256")),
    );
}

#[test]
fn source_enum_coverage_uses_the_instantiated_payload_product() {
    let source = |ty: &str, arms: &str| {
        format!(
            "enum Choice[T] {{ Pair(Bool, T)\nEnd }}\n{}",
            pick(ty, arms)
        )
    };
    check(&source("Choice[Never]", "Choice::End => 0"), None);
    check(
        &source("Choice[Never]", "Choice::End => 0, _ => 1"),
        Some((UNREACHABLE, "_")),
    );
    check(
        &source("Choice[Bool]", "Choice::End => 0"),
        Some(("MATCH_NON_EXHAUSTIVE", "Choice::End")),
    );
    check(
        &source(
            "Choice[Never]",
            "Choice::Pair(_, _) => false, Choice::End => 0",
        ),
        Some((UNREACHABLE, "Choice::Pair(_, _)")),
    );
    check(
        &source(
            "Choice[Never]",
            "Choice::Pair(_, _) if flag => 1, Choice::End => 0",
        ),
        Some((UNREACHABLE, "Choice::Pair(_, _)")),
    );
    check(
        "enum Choice[T] { Value(T)\nEnd }\nfn f[T](x: Choice[T]) -> i64 = match x { Choice::End => 1 }\nfn main!() -> Unit = ()",
        Some(("MATCH_NON_EXHAUSTIVE", "Choice::End")),
    );
    let end_only = "fn empty(x: Choice[Never]) -> i64 = match x { Choice::End => 0 }";
    let both =
        "fn both(x: Choice[Bool]) -> i64 = match x { Choice::Pair(_, _) => 1, Choice::End => 0 }";
    for (a, b) in [(end_only, both), (both, end_only)] {
        check(
            &format!("enum Choice[T] {{ Pair(Bool, T)\nEnd }}\n{a}\n{b}\nfn main!() -> Unit = ()"),
            None,
        );
    }
}

#[test]
fn source_product_duplicates_use_the_whole_validated_row() {
    let source = |arms: &str| {
        format!(
            "enum Tag {{ Pair(Bool, Bool)\nOther(Bool, Bool)\nEnd }}\n{}",
            pick("Tag", arms)
        )
    };
    let row = "Tag::Pair(true, _)";
    for (earlier, later) in [
        (row, row),
        ("Tag::Pair(true, ..)", "Tag::Pair((true), value)"),
        ("whole @ Tag::Pair(true, false)", "Tag::Pair(true, false)"),
    ] {
        for guard in ["", " if flag"] {
            check(
                &source(&format!(
                    "{earlier} => 0, Tag::Other(true, _) => 3, {later}{guard} => false, _ => 2"
                )),
                Some((UNREACHABLE, later)),
            );
        }
        check(
            &source(&format!("{earlier} if flag => 0, {later} => 1, _ => 2")),
            None,
        );
    }
    for other in [
        "Tag::Pair(_, true)",
        "Tag::Pair(false, _)",
        "Tag::Other(true, _)",
    ] {
        check(&source(&format!("{row} => 0, {other} => 1, _ => 2")), None);
    }
}

#[test]
fn product_equality_uses_typed_literals_and_nested_field_positions() {
    let source = |arms: &str| {
        format!(
            "enum Tag {{ Row((i64, Str), Opt[Bool])\nEnd }}\n{}",
            pick("Tag", arms)
        )
    };
    let first = r#"Tag::Row((1_0, "a"), Some(true))"#;
    let equal = r#"Tag::Row((10, "\u{61}"), Some(true))"#;
    check(
        &source(&format!("{first} => 0, {equal} => 1, _ => 2")),
        Some((UNREACHABLE, equal)),
    );
    for other in [
        r#"Tag::Row((10, "b"), Some(true))"#,
        r#"Tag::Row((11, "a"), Some(true))"#,
        r#"Tag::Row((10, "a"), None)"#,
        r#"Tag::Row((10, "a"), Some(false))"#,
    ] {
        check(
            &source(&format!("{first} => 0, {other} => 1, _ => 2")),
            None,
        );
    }
}

#[test]
fn product_equality_distinguishes_an_inner_field_from_the_next_outer_field() {
    let source = format!(
        "enum Tag {{ Row((Bool, Bool), Bool)\nEnd }}\n{}",
        pick(
            "Tag",
            "Tag::Row((true, _), true) => 0, Tag::Row((true, true), _) => 1, _ => 2"
        )
    );
    check(&source, None);
}

#[test]
fn a_product_with_an_unclassified_field_is_not_keyed_by_its_other_fields() {
    let source = format!(
        "enum Tag {{ Row(f64, Bool)\nEnd }}\n{}",
        pick(
            "Tag",
            "Tag::Row(1.0, true) => 0, Tag::Row(2.0, true) => 1, _ => 2"
        )
    );
    check(&source, None);
}

#[test]
fn invalid_patterns_and_guards_still_precede_duplicate_product_diagnostics() {
    let source = |arms: &str| format!("enum Tag {{ Row(i8, Bool)\nEnd }}\n{}", pick("Tag", arms));
    check(
        &source("Tag::Row(1, _) => 0, Tag::Row(1, _) => 1, Tag::Row(128, _) => 2, _ => 3"),
        Some(("INT_OVERFLOW", "128")),
    );
    check(
        &source("Tag::Row(1, _) => 0, Tag::Row(1, _) if 7 => 1, _ => 2"),
        Some(("MATCH_GUARD_TYPE_MISMATCH", "7")),
    );
}

#[test]
fn proper_product_containment_is_a_warning_and_not_a_result_or_coverage_fact() {
    let tag = |arms: &str| {
        format!(
            "enum Tag {{ Pair(Bool, Bool)\nEnd }}\n{}",
            pick("Tag", arms)
        )
    };
    let broad = "Tag::Pair(true, _)";
    let narrow = "Tag::Pair(true, false)";
    for guard in ["", " if flag"] {
        let source = tag(&format!("{broad} => 0, {narrow}{guard} => 1, _ => 2"));
        let outcome = attempt(&source);
        let CompileAttempt::Succeeded(success) = &outcome else {
            panic!("{}", outcome.render_human())
        };
        let [warning] = success.diagnostics().diagnostics() else {
            panic!("{}", outcome.render_human())
        };
        assert_eq!(warning.severity(), eglur_diagnostics::Severity::Warning);
        assert_eq!(warning.code().as_str(), "MATCH_SHADOWED_ARM");
        let range = warning
            .primary_span()
            .as_source()
            .unwrap()
            .file_span()
            .range();
        assert_eq!(
            source[range.start().as_usize()..range.end().as_usize()].trim(),
            narrow
        );
        let [witness] = warning.related() else {
            panic!("missing earlier pattern")
        };
        let range = witness.span().file_span().range();
        assert_eq!(
            source[range.start().as_usize()..range.end().as_usize()].trim(),
            broad
        );
        assert!(outcome.render_human().contains("MATCH_SHADOWED_ARM"));
        assert!(outcome.compiler_result().unwrap().succeeded());
    }

    for arms in [
        format!("{narrow} => 1, {broad} => 0, _ => 2"),
        format!("{broad} if flag => 0, {narrow} => 1, _ => 2"),
        format!("{broad} => 0, Tag::Pair(false, true) => 1, _ => 2"),
    ] {
        let CompileAttempt::Succeeded(success) = attempt(&tag(&arms)) else {
            panic!("{arms}")
        };
        assert!(success.diagnostics().diagnostics().is_empty(), "{arms}");
    }
    check(
        &tag(&format!("{broad} => 0, {narrow} => false, _ => 2")),
        Some(("MATCH_ARM_TYPE_MISMATCH", "false")),
    );

    // Whether the earlier witness is retained across the disjoint middle arm
    // cannot change the result of type checking.
    let prefix = format!("{broad} => 0, Tag::Pair(false, true) => 1");
    check(&tag(&format!("{prefix}, {narrow} => 2, _ => 3")), None);
    check(
        &tag(&format!("{prefix}, {narrow} => false, _ => 3")),
        Some(("MATCH_ARM_TYPE_MISMATCH", "false")),
    );

    let CompileAttempt::Rejected(rejected) = attempt(&tag(&format!("{broad} => 0, {narrow} => 1")))
    else {
        panic!("missing Tag::End must reject the match");
    };
    assert_eq!(
        rejected.errors().first_error().code().as_str(),
        "MATCH_NON_EXHAUSTIVE"
    );
}

#[test]
fn bare_tuple_patterns_distinguish_equality_from_containment() {
    let first = "(true, _) => 0";
    let tuple = |next: &str| pick("(Bool, Bool)", &format!("{first}, {next}, _ => 2"));
    check(
        &tuple("(true, x) => false"),
        Some((UNREACHABLE, "(true, x)")),
    );
    check(&tuple("(true, false) => 1"), None);
    check(
        &tuple("(true, false) => false"),
        Some(("MATCH_ARM_TYPE_MISMATCH", "false")),
    );
}

#[test]
fn opaque_source_payload_patterns_are_not_evidence_of_a_gap() {
    let source = |arms: &str| {
        format!(
            "enum Tag {{ Pair(Bool, Bool)\nEnd }}\n{}",
            pick("Tag", arms)
        )
    };
    let pair = "Tag::Pair(true, _) => 0, Tag::Pair(false, _) => 1";
    let unknown = attempt(&source(&format!("{pair}, Tag::End => 2")));
    assert!(
        matches!(unknown, CompileAttempt::Unsupported(_)),
        "{}",
        unknown.render_human()
    );
    check(
        &source("Tag::Pair(true, _) => 0"),
        Some(("MATCH_NON_EXHAUSTIVE", "Tag::Pair(true, _)")),
    );
    check(
        &source(&format!("{pair}, Tag::Pair(_, _) => 3, Tag::End => 2")),
        None,
    );
    check(
        &source(&format!("{pair}, Tag::End => 2, _ => false")),
        Some(("MATCH_ARM_TYPE_MISMATCH", "false")),
    );
    check(&source("Tag::Pair(true, _) => 0, _ => 2"), None);
    check(
        &source("Tag::Pair(true, _) => 0, Tag::Pair(_, _) => 0, Tag::End => 0, _ => 0"),
        Some((UNREACHABLE, "_")),
    );
}

#[test]
fn a_literal_in_one_product_arm_leaves_an_input_for_the_fallback() {
    let program = |arms: &str| {
        format!(
            "enum Tag {{ Pair(Bool, Bool)\nEnd }}\n{}",
            pick("Tag", arms)
        )
    };
    for arms in [
        "Tag::Pair(true, _) => { return 0 }, Tag::Pair(_, _) => 1, _ => 2",
        "Tag::Pair(true, _) => { return 0 }, Tag::End => { return 1 }, _ => 2",
    ] {
        check(&program(arms), None);
    }
    check(
        &program("Tag::Pair(true, _) => { return 0 }, Tag::Pair(true, _) => 1, Tag::End => false"),
        Some((UNREACHABLE, "Tag::Pair(true, _)")),
    );
    check(
        &program("Tag::Pair(true, _) => { return 0 }, Tag::Pair(_, true) => 1, Tag::End => false"),
        Some(("MATCH_ARM_TYPE_MISMATCH", "false")),
    );
    check(
        &program("Tag::Pair(true, _) => { return 0 }, Tag::Pair(_, _) => 1, Tag::End => false"),
        Some(("MATCH_ARM_TYPE_MISMATCH", "false")),
    );
    check(
        &program("Tag::Pair(true, _) => 0, Tag::End => 1"),
        Some(("MATCH_NON_EXHAUSTIVE", "Tag::Pair(true, _)")),
    );
}

#[test]
fn an_enum_profile_without_inhabitance_cannot_seal_an_impossible_arm() {
    use eglur_sema::{CompileCapability, TypecheckCapability};
    let cap = CompileCapability::Typecheck(TypecheckCapability::AnalyzeInhabitance);
    let full = SupportProfile::semantic_core_v1();
    let reduced = SupportProfile::compile_only(
        full.schema(),
        eglur_driver::SupportProfileId::new("enum-without-inhabitance").unwrap(),
        full.compile_capabilities().filter(|c| *c != cap),
    )
    .unwrap();
    let catalog = TrustedCatalog::first_slice().unwrap();
    for (value, sibling) in [
        ("0", "End"),
        ("false", "End"),
        ("0", "Data(Opt[i64])"),
        ("false", "Data(Opt[i64])"),
    ] {
        let source = format!(
            "enum Tag {{ Dead(Never)\n{sibling} }}\nfn f(x: Tag) -> i64 = match x {{ Tag::Dead(_) => {value}, _ => 1 }}\nfn main!() -> Unit = ()"
        );
        let mut sess = session(&source);
        let analysis = sess
            .resolve_for(ProgramMode::Executable, &reduced, Some(&catalog))
            .unwrap();
        assert!(
            analysis
                .trace()
                .missing()
                .any(|entry| entry.capability() == cap),
            "{source}"
        );
        let result = CompileAttempt::finalize(sess.seal(None).unwrap(), None).unwrap();
        assert!(
            matches!(result, CompileAttempt::Unsupported(_)),
            "{}",
            result.render_human()
        );
    }
}

#[test]
fn an_unclassified_enum_sibling_cannot_make_an_empty_case_possible() {
    let decl = "enum Tag { Data(Opt[i64])\nDead(Never) }\n";
    for (ty, head) in [
        ("Tag", "Tag::Dead(..)"),
        ("(Tag, Bool)", "(Tag::Dead(..), _)"),
    ] {
        let source =
            |guard: &str| format!("{decl}{}", pick(ty, &format!("{head}{guard} => 1, _ => 2")));
        check(&source(" if flag"), Some((UNREACHABLE, head)));
        check(&source(" if 17"), Some(("MATCH_GUARD_TYPE_MISMATCH", "17")));
    }
    check(
        &format!("{decl}{}", pick("Tag", "Tag::Data(_) => 1, _ => 2")),
        None,
    );
}

#[test]
fn a_selected_variant_requires_its_instantiated_payload_to_have_a_value() {
    for (decl, ty, possible) in [
        ("enum E { Stop\nData((Bool, Never)) }", "E", false),
        ("enum E { Stop\nData(Box[Never]) }", "E", false),
        ("enum Empty {}\nenum E { Stop\nData(Empty) }", "E", false),
        ("enum E[T] { Stop\nData((Bool, T)) }", "E[Never]", false),
        ("enum E[T] { Stop\nData((Bool, T)) }", "E[Bool]", true),
        ("enum E { Stop\nData(Box[E]) }", "E", true),
    ] {
        for (ty, head) in [
            (ty.to_owned(), "E::Data(_)"),
            (format!("(Bool, {ty})"), "(_, E::Data(_))"),
        ] {
            let source = |guard: &str| {
                format!(
                    "{decl}\n{}",
                    pick(&ty, &format!("{head}{guard} => 1, _ => 2"))
                )
            };
            check(
                &source(" if flag"),
                (!possible).then_some((UNREACHABLE, head)),
            );
            check(&source(" if 17"), Some(("MATCH_GUARD_TYPE_MISMATCH", "17")));
        }
    }
}

#[test]
fn a_live_outer_variant_does_not_hide_an_empty_selected_inner_variant() {
    let decl = "enum Inner { Live\nDead((Bool, Never)) }\nenum Outer { Stop\nData(Opt[Inner]) }";
    for (ty, head) in [
        ("Outer", "Outer::Data(Some(Inner::Dead(_)))"),
        ("(Outer, Bool)", "(Outer::Data(Some(Inner::Dead(_))), _)"),
        ("Opt[Inner]", "Some(Inner::Dead(_))"),
        ("Res[Inner, Bool]", "Ok(Inner::Dead(_))"),
        ("Opt[Res[Inner, Bool]]", "Some(Ok(Inner::Dead(_)))"),
    ] {
        let source = format!("{decl}\n{}", pick(ty, &format!("{head} => false, _ => 1")));
        check(&source, Some((UNREACHABLE, head)));
    }
}

#[test]
fn selected_payloads_distinguish_type_arguments_and_include_omitted_fields() {
    let decl = "enum E[T] { Stop\nData(Bool, (Bool, T)) }";
    let live = "(E::Data(_, ..), _)";
    let dead = "(_, E::Data(_, ..))";
    let source = format!(
        "{decl}\n{}",
        pick(
            "(E[Bool], E[Never])",
            &format!("{live} if flag => 0, {dead} => false, _ => 1")
        )
    );
    check(&source, Some((UNREACHABLE, dead)));
}

#[test]
fn a_reduced_profile_distinguishes_shallow_live_payloads_from_missing_proofs() {
    use eglur_driver::CompileDisposition::{Succeeded, Unsupported};
    use eglur_sema::{CompileCapability, TypecheckCapability};
    let cap = CompileCapability::Typecheck(TypecheckCapability::AnalyzeInhabitance);
    let full = SupportProfile::semantic_core_v1();
    let reduced = SupportProfile::compile_only(
        full.schema(),
        eglur_driver::SupportProfileId::new("selected-payload").unwrap(),
        full.compile_capabilities().filter(|c| *c != cap),
    )
    .unwrap();
    let catalog = TrustedCatalog::first_slice().unwrap();
    for (payload, expected) in [("Opt[Bool]", Succeeded), ("Box[Never]", Unsupported)] {
        for (ty, head) in [("E", "E::Data(_)"), ("(E, Bool)", "(E::Data(_), _)")] {
            let source = format!(
                "enum E {{ Stop\nData({payload}) }}\n{}",
                pick(ty, &format!("{head} => 0, _ => 1"))
            );
            let mut sess = session(&source);
            let analysis = sess
                .resolve_for(ProgramMode::Executable, &reduced, Some(&catalog))
                .unwrap();
            assert_eq!(
                analysis.trace().missing().any(|e| e.capability() == cap),
                expected == Unsupported,
                "{source}"
            );
            let result = CompileAttempt::finalize(sess.seal(None).unwrap(), None).unwrap();
            assert_eq!(result.disposition(), expected, "{}", result.render_human());
        }
    }
}

#[test]
fn an_unclassified_selected_payload_cannot_decide_reachability_or_a_result_mismatch() {
    let decl = "enum A[T] { Next(Box[A[i64]]) }\nenum E { Stop\nData(A[Bool]) }";
    for (ty, head) in [("E", "E::Data(_)"), ("(E, Bool)", "(E::Data(_), _)")] {
        for value in ["0", "false"] {
            let source = format!(
                "{decl}\n{}",
                pick(ty, &format!("{head} => {value}, _ => 1"))
            );
            let result = attempt(&source);
            assert!(
                matches!(result, CompileAttempt::Unsupported(_)),
                "{source}\n{}",
                result.render_human()
            );
        }
    }
}

#[test]
fn undecided_enum_payloads_do_not_become_missing_or_impossible_variants() {
    for source in [
        "enum Choice[T] { Value(T)\nEnd }\nfn f(x: Choice[(Never, i64)]) -> i64 = match x { Choice::End => 0 }",
        "enum W { Dead(Box[Never])\nEnd }\nfn f(x: W) -> i64 = match x { W::End => 0 }",
    ] {
        let result = attempt(&format!("{source}\nfn main!() -> Unit = ()"));
        assert!(
            matches!(result, CompileAttempt::Unsupported(_)),
            "{}",
            result.render_human()
        );
    }
    check(
        "enum Empty {}\nfn f(x: Empty) -> i64 = match x { _ => 1 }\nfn main!() -> Unit = ()",
        Some((UNREACHABLE, "_")),
    );
    let mut broken = session(
        "enum Broken { Base\nBad(Missing) }\nfn f(x: Broken) -> i64 = match x { Broken::Base => 1 }\nfn main!() -> Unit = ()",
    );
    let catalog = TrustedCatalog::first_slice().unwrap();
    broken
        .resolve(&SupportProfile::semantic_core_v1(), Some(&catalog))
        .unwrap();
    assert_eq!(
        super::diagnostic_codes(&broken.into_diagnostics(None)),
        ["NAME_NOT_FOUND"]
    );
}

#[test]
fn nominal_literal_coverage_excludes_only_the_shadowed_result() {
    let source = |arms: &str| format!("{TAG}{}", pick("Tag", arms));
    for value in ["42", "false"] {
        let arms = format!("Tag::Byte(0) => 42, Tag::Byte(0) => {value}, _ => 42");
        check(&source(&arms), Some((UNREACHABLE, "Tag::Byte(0)")));
    }
    check(
        &source("Tag::Byte(0) if flag => 42, Tag::Byte(0) => 7, _ => 42"),
        None,
    );
    for arms in [
        "Tag::Byte(0) if flag => 42, Tag::Byte(0) => false, _ => 42",
        "Tag::Byte(0) => 42, Tag::Other(0) => false, _ => 42",
    ] {
        check(&source(arms), Some(("MATCH_ARM_TYPE_MISMATCH", "false")));
    }
    check(
        &source("Tag::Byte(0) => 42, Tag::Byte(256) => 42, Tag::Byte(0) => false, _ => 42"),
        Some(("INT_OVERFLOW", "256")),
    );
}

#[test]
fn whole_nominal_variants_shadow_later_payloads_and_guards() {
    for (first, repeated, guard) in [
        ("Tag::End", "Tag::End", ""),
        ("Tag::Byte(_)", "Tag::Byte(0)", ""),
        ("Tag::Byte(_)", "Tag::Byte(_)", " if flag"),
    ] {
        let arms = format!("{first} => 42, {repeated}{guard} => false, _ => 7");
        check(
            &format!("{TAG}{}", pick("Tag", &arms)),
            Some((UNREACHABLE, repeated)),
        );
    }
}

#[test]
fn nominal_payload_coverage_excludes_only_a_fully_covered_tail() {
    for (count, value, expected) in [
        (256, "42", Some((UNREACHABLE, "Tag::Byte(_)"))),
        (256, "false", Some((UNREACHABLE, "Tag::Byte(_)"))),
        (255, "false", Some(("MATCH_ARM_TYPE_MISMATCH", "false"))),
        (255, "42", None),
    ] {
        let heads = (0..count).map(|i| format!("Tag::Byte({i})"));
        let tail = format!("Tag::Byte(_) => {value}, _ => 42");
        let source = finite_match("Tag", "", heads, &tail);
        check(&format!("{TAG}{source}"), expected);
    }
}

#[test]
fn shadowed_nominal_arm_still_validates_but_its_guard_cannot_stop_later_arms() {
    let source = |arms: &str| format!("{TAG}{}", ordered("Tag", "Tag::End", arms));
    for (arms, code, site) in [
        (
            "Tag::Byte(0) => n(), Tag::Byte(0) if 123 => n(), _ => n()",
            "MATCH_GUARD_TYPE_MISMATCH",
            "123",
        ),
        (
            "Tag::Byte(0) => n(), Tag::Byte(0) => n().0, _ => n()",
            "TUPLE_PROJECTION_NON_TUPLE",
            "n().0",
        ),
        (
            "Tag::Byte(0) => n(), Tag::Byte(0) if test({ return 7 }) => n(), _ => false",
            "MATCH_ARM_TYPE_MISMATCH",
            "false",
        ),
        (
            "Tag::Byte(0) => n(), Tag::Byte(0) if test({ return 7 }) => n(), _ => n()",
            UNREACHABLE,
            "Tag::Byte(0)",
        ),
    ] {
        check(&source(arms), Some((code, site)));
    }
}

#[test]
fn all_distinct_unguarded_values_cover_an_integer_or_constructor_payload() {
    for (ty, prefix, constructor, fallback) in [
        ("u8", "", "", "leftover"),
        ("Opt[u8]", "None => 42, ", "Some", "Some(_)"),
        ("Res[u8, u8]", "Err(_) => 42, ", "Ok", "Ok(_)"),
    ] {
        let heads = (0..=255).map(|n| {
            if constructor.is_empty() {
                n.to_string()
            } else {
                format!("{constructor}({n})")
            }
        });
        check(&finite_match(ty, prefix, heads.clone(), ""), None);
        for value in ["42", "false"] {
            let tail = format!("{fallback} => {value}");
            check(
                &finite_match(ty, prefix, heads.clone(), &tail),
                Some((UNREACHABLE, fallback)),
            );
        }
    }
}

#[test]
fn a_missing_or_guarded_value_leaves_a_reachable_remainder() {
    let heads = (0..255).map(|n| format!("Some({n})"));
    let probe = |tail| finite_match("Opt[u8]", "None => 42, ", heads.clone(), tail);
    for tail in ["", "Some(255) if true => 42"] {
        check(&probe(tail), Some(("MATCH_NON_EXHAUSTIVE", "None")));
    }
    check(&probe("Some(255) if true => 42, Some(_) => 42"), None);
    check(
        &probe("Some(2_54) => 42, Some(_) => 42"),
        Some((UNREACHABLE, "Some(2_54)")),
    );
    check(
        &finite_match("u8", "0_0 => 42, ", (1..255).map(|n| n.to_string()), ""),
        Some(("MATCH_NON_EXHAUSTIVE", "0_0")),
    );
}

#[test]
fn integer_coverage_is_local_to_the_constructor_and_exact_integer_domain() {
    let heads = (0..=255).map(|n| format!("Ok({n})"));
    check(
        &finite_match("Res[u8, u8]", "", heads.clone(), "Err(_) => 42"),
        None,
    );
    check(
        &finite_match("Res[u8, u8]", "", heads, "Ok(_) => false, Err(_) => 42"),
        Some((UNREACHABLE, "Ok(_)")),
    );
    let split = (0..=255).map(|n| {
        if n % 2 == 0 {
            format!("Ok({n})")
        } else {
            format!("Err({n})")
        }
    });
    check(&finite_match("Res[u8, u8]", "", split, "_ => 42"), None);
    check(
        &finite_match("u64", "", (0..=255).map(|n| n.to_string()), "_ => 42"),
        None,
    );

    let heads = (0..=255).map(|n| format!("Err({n})"));
    let probe = |tail| {
        finite_match(
            "Res[Bool, Union[i64, Str]]",
            "Ok(_) => 42, ",
            heads.clone(),
            tail,
        )
    };
    check(&probe("Err(_) => 42"), None);
    check(
        &probe("Err(2_55) if true => 42, Err(_) => 42"),
        Some((UNREACHABLE, "Err(2_55)")),
    );
}

#[test]
fn an_invalid_head_does_not_apply_its_guard_exit_to_the_previous_head() {
    let source = ordered(
        "Opt[i64]",
        "Some(0)",
        "None => n(), Some(0) if test(7) => n(), Some(true) if test({ return 7 }) => n(), Some(0) => false, _ => n()",
    );
    let mut session = session(&source);
    session
        .resolve(
            &SupportProfile::semantic_core_v1(),
            Some(&TrustedCatalog::first_slice().unwrap()),
        )
        .unwrap();
    assert_eq!(
        super::diagnostic_codes(&session.into_diagnostics(None)),
        ["PATTERN_TYPE_MISMATCH", "MATCH_ARM_TYPE_MISMATCH"]
    );
}

#[test]
fn float_pattern_equality_uses_the_matched_precision() {
    for ty in ["f16", "bf16", "f32", "f64"] {
        check(
            &pick(ty, "1.0 => 1, 1.00 => 2, _ => 3"),
            Some((UNREACHABLE, "1.00")),
        );
        check(&pick(ty, "1.0 if flag => 1, 1.00 => 2, _ => 3"), None);
    }

    let tie = "1.00048828125";
    check(
        &pick("f16", &format!("1.0 => 1, {tie} if flag => 2, _ => 3")),
        Some((UNREACHABLE, tie)),
    );
    check(&pick("f32", &format!("1.0 => 1, {tie} => 2, _ => 3")), None);
    check(
        &pick(
            "Opt[f16]",
            "Some(1.0) => 1, Some(1.00048828125) => 2, _ => 3",
        ),
        Some((UNREACHABLE, "Some(1.00048828125)")),
    );
    check(
        &pick(
            "(bf16, Bool)",
            "(1.0, true) => 1, (1.0001, true) => 2, _ => 3",
        ),
        Some((UNREACHABLE, "(1.0001, true)")),
    );
    check(
        &pick("f16", "0.0 => 1, 1.0 => 2"),
        Some(("MATCH_NON_EXHAUSTIVE", "0.0")),
    );
}

#[test]
fn float_overflow_is_reported_on_expression_and_pattern_tokens() {
    for source in [
        "fn value() -> f16 = 65520.0\nfn main!() -> Unit = ()\n",
        "fn value() -> f16 = -65520.0\nfn main!() -> Unit = ()\n",
        "fn take(x: f16) -> Unit = ()\nfn main!() -> Unit = take(65520.0)\n",
    ] {
        check(source, Some(("FLOAT_LITERAL_OVERFLOW", "65520.0")));
    }

    check(
        &pick("f16", "65520.0 => 1, _ => 2"),
        Some(("FLOAT_LITERAL_OVERFLOW", "65520.0")),
    );
    check(
        "fn value() -> f16 = 65519.0\nfn main!() -> Unit = ()\n",
        None,
    );
}

#[test]
fn float_overflow_reports_the_canonical_or_default_dtype() {
    for (source, dtype) in [
        (
            "type Half = f16\nfn value() -> Half = 65520.0\nfn main!() -> Unit = ()\n",
            "f16",
        ),
        ("fn main!() -> Unit { let x = 1.0e309 }\n", "f64"),
    ] {
        let CompileAttempt::Rejected(rejected) = attempt(source) else {
            panic!("expected overflow: {source}");
        };
        let diagnostic = rejected.errors().first_error();
        assert_eq!(diagnostic.code().as_str(), "FLOAT_LITERAL_OVERFLOW");
        assert_eq!(diagnostic.data().get("dtype"), Some(&dtype.into()));
    }
}
