use super::*;

fn run_conditional_fixture(id: &str) -> eglur_driver::CompletedExecution {
    let suite: serde_yaml::Value = serde_yaml::from_str(include_str!(
        "../../../../../tests/conformance/core/conditionals.yaml"
    ))
    .unwrap();
    let case = suite["tests"]
        .as_sequence()
        .unwrap()
        .iter()
        .find(|case| case["id"].as_str() == Some(id))
        .unwrap_or_else(|| panic!("missing conditional fixture: {id}"));

    let (program, catalog, profile) = compile_single(case["code"].as_str().unwrap());
    completed(&program, &catalog, &profile)
}

#[test]
fn or_pattern_commits_the_first_binding_before_the_guard() {
    for (id, expected) in [
        ("CFL-or-patterns-may-share-one-binding-name-and-type", "4"),
        (
            "CFL-false-guard-skips-remaining-or-pattern-alternatives",
            "0",
        ),
    ] {
        let result = run_conditional_fixture(id);
        assert_eq!(ok_str(result.value()), expected);
    }
}

#[test]
fn nested_alternatives_roll_back_failed_bindings_and_do_not_retry_the_guard() {
    for (input, expected) in [
        ("(false, true)", "0"),
        ("(false, false)", "0"),
        ("(true, true)", "1"),
    ] {
        let source = format!(
            "fn main!() -> Res[Str, Str] {{\n let p = Some({input})\n\
             let n = match p {{ Some((x, true) | (false, x)) if x => 1, _ => 0 }}\n\
             yield Ok(to_str(n)) }}"
        );
        let (program, catalog, profile) = compile_single(&source);
        assert_eq!(
            ok_str(completed(&program, &catalog, &profile).value()),
            expected
        );
    }
}

#[test]
fn reversing_alternatives_changes_the_value_seen_by_the_guard() {
    for (pattern, expected) in [
        ("(x, true) | (false, x)", "0"),
        ("(false, x) | (x, true)", "1"),
        ("(x, false) | (false, x)", "1"),
    ] {
        let source = format!(
            "fn main!() -> Res[Str, Str] {{\n let p = (false, true)\n\
             let n = match p {{ {pattern} if x => 1, _ => 0 }}\n\
             yield Ok(to_str(n)) }}"
        );
        let (program, catalog, profile) = compile_single(&source);
        assert_eq!(
            ok_str(completed(&program, &catalog, &profile).value()),
            expected
        );
    }
}

#[test]
fn contained_product_pattern_keeps_first_match() {
    let result = run_conditional_fixture("CFL-contained-product-pattern-keeps-first-match");
    assert_eq!(result.process_status(), 0);
    assert_eq!(ok_str(result.value()), "first");
}

#[test]
fn returning_from_a_call_argument_does_not_widen_the_match_result() {
    let result = run_conditional_fixture("CFL-no-normal-arm-does-not-widen-match-result");
    assert_eq!(result.process_status(), 0);
    assert_eq!(ok_str(result.value()), "normal");
    assert_eq!(
        result.events(),
        [eglur_driver::RuntimeEvent::Emitted("early".into())]
    );
}

#[test]
fn residual_matches_execute_with_only_the_possible_arm() {
    let source = r#"
import std::test::emit!
fn empty(x: Opt[Never]) -> Str = match x { None => "none" }
fn success(x: Res[Str, Never]) -> Str = match x { Ok(s) => s }
fn failure(x: Res[Never, Str]) -> Str = match x { Err(e) => e }
fn main!() -> Unit {
  emit!(empty(None))
  emit!(success(Ok("ok")))
  emit!(failure(Err("err")))
}
"#;
    let (program, catalog, profile) = compile_single(source);
    assert_eq!(
        completed(&program, &catalog, &profile).events(),
        ["none", "ok", "err"].map(|s| eglur_driver::RuntimeEvent::Emitted(s.into()))
    );
}

#[test]
fn residual_matches_execute_through_two_parameter_payloads() {
    let source = r#"
import std::test::emit!
enum Both[A, B] { V(A, B) }
enum Envelope[A, B] { Held(Both[B, A]) }
fn success(x: Res[Str, Envelope[i64, Never]]) -> Str = match x { Ok(s) => s }
fn payload(x: Opt[Envelope[i64, i64]]) -> Str = match x { None => "none", Some(_) => "some" }
fn main!() -> Unit {
  emit!(success(Ok("ok")))
  emit!(payload(Some(Envelope::Held(Both::V(1, 2)))))
}
"#;
    let (program, catalog, profile) = compile_single(source);
    assert_eq!(
        completed(&program, &catalog, &profile).events(),
        ["ok", "some"].map(|s| eglur_driver::RuntimeEvent::Emitted(s.into()))
    );
}

#[test]
fn irrefutable_tuple_trailing_rest_executes_the_conformance_examples() {
    for (id, expected) in [
        ("CFL-match-supports-rest-pattern-token", "1"),
        ("CFL-tail-rest-pattern-may-absorb-zero-tuple-elements", "7"),
    ] {
        let result = run_conditional_fixture(id);
        assert_eq!(ok_str(result.value()), expected, "{id}");
    }
}

#[test]
fn tuple_trailing_rest_matches_expanded_wildcards() {
    for (head, fallback) in [
        ("(name, true, _, _)", "(_, _, _, _)"),
        ("(name, true, ..)", "(..)"),
    ] {
        let source = format!(
            r#"
import std::test::emit!
fn pick(x: (Str, Bool, Bool, Bool), enabled: Bool) -> Str = match x {{
  {head} if enabled => name,
  (_, false, _, _) => "miss",
  {fallback} => "fallback"
}}
fn observed!() -> Bool {{
  emit!("field")
  yield false
}}
fn main!() -> Unit {{
  emit!(pick(("kept", true, observed!(), true), true))
  emit!(pick(("unused", true, true, false), false))
  emit!(pick(("unused", false, true, false), true))
}}
"#
        );
        let (program, catalog, profile) = compile_single(&source);
        assert_eq!(
            completed(&program, &catalog, &profile).events(),
            ["field", "kept", "fallback", "miss"]
                .map(|s| eglur_driver::RuntimeEvent::Emitted(s.into()))
        );
    }
}

#[test]
fn positional_variant_trailing_rest_preserves_identity_and_prefix_bindings() {
    for (pair, bit, zero) in [
        (
            "Tag::Pair((name, _), true, _)",
            "Tag::Bit(_)",
            "Tag::Zero()",
        ),
        (
            "Tag::Pair((name, _, ..), true, ..)",
            "Tag::Bit(..)",
            "Tag::Zero(..)",
        ),
    ] {
        let source = format!(
            r#"
import std::test::emit!
enum Tag {{ Pair((Str, Bool), Bool, Bool)
Other((Str, Bool), Bool, Bool)
Bit(Bool)
Zero()
End }}
fn pick(x: Tag) -> Str = match x {{
  {pair} => name,
  {bit} => "bit",
  {zero} => "zero",
  _ => "other"
}}
fn main!() -> Unit {{
  emit!(pick(Tag::Pair(("kept", false), true, false)))
  emit!(pick(Tag::Pair(("unused", true), false, false)))
  emit!(pick(Tag::Other(("unused", false), true, false)))
  emit!(pick(Tag::Bit(false)))
  emit!(pick(Tag::Zero()))
  emit!(pick(Tag::End))
}}
"#
        );
        let (program, catalog, profile) = compile_single(&source);
        assert_eq!(
            completed(&program, &catalog, &profile).events(),
            ["kept", "other", "other", "bit", "zero", "other"]
                .map(|s| eglur_driver::RuntimeEvent::Emitted(s.into()))
        );
    }
}

#[test]
fn stopped_enum_guards_return_bound_fields_and_preserve_other_variants() {
    let source = r#"
import std::test::emit!
enum Tag { Pair(Str, Bool)
Other(Str, Bool)
End }
fn test(s: Str) -> Bool = true
fn pick(x: Tag) -> Str = match x {
  Tag::Pair(name, ..) if test({ return name }) => "ignored",
  Tag::Pair(..) => true,
  Tag::Other(name, ..) => name,
  _ => "end"
}
fn main!() -> Unit {
  emit!(pick(Tag::Pair("early", true)))
  emit!(pick(Tag::Other("other", true)))
  emit!(pick(Tag::End))
}
"#;
    let (program, catalog, profile) = compile_single(source);
    assert_eq!(
        completed(&program, &catalog, &profile).events(),
        ["early", "other", "end"].map(|s| eglur_driver::RuntimeEvent::Emitted(s.into()))
    );
}

#[test]
fn complete_tuple_column_keeps_earlier_arms_in_source_order() {
    let source = r#"
import std::test::emit!
fn pick(x: (Bool, Opt[Bool])) -> Str = match x {
  (true, _) => "first",
  (_, Some(true)) => "on",
  (_, Some(false)) => "off",
  (_, None) => "empty"
}
fn main!() -> Unit {
  emit!(pick((true, None)))
  emit!(pick((false, Some(true))))
  emit!(pick((false, Some(false))))
  emit!(pick((false, None)))
}
"#;
    let (program, catalog, profile) = compile_single(source);
    assert_eq!(
        completed(&program, &catalog, &profile).events(),
        ["first", "on", "off", "empty"].map(|s| eglur_driver::RuntimeEvent::Emitted(s.into()))
    );
}

#[test]
fn nested_tuple_patterns_select_by_field_and_guard() {
    let source = r#"
import std::test::emit!
fn pick(x: Opt[Res[(Bool, i64), Str]], enabled: Bool) -> i64 = match x {
  Some(Ok((true, value))) if enabled => value,
  Some(Ok((_, 2))) => 20,
  _ => 0
}
fn main!() -> Unit {
  emit!(to_str(pick(Some(Ok((true, 2))), true)))
  emit!(to_str(pick(Some(Ok((true, 2))), false)))
  emit!(to_str(pick(Some(Ok((false, 3))), true)))
  emit!(to_str(pick(None, true)))
}
"#;
    let (program, catalog, profile) = compile_single(source);
    assert_eq!(
        completed(&program, &catalog, &profile).events(),
        ["2", "20", "0", "0"].map(|s| eglur_driver::RuntimeEvent::Emitted(s.into()))
    );
}

#[test]
fn mixed_residual_match_executes_each_constructor_path() {
    let source = r#"
import std::test::emit!
type Choice = Opt[Res[Str, Str]]
fn pick(x: Choice) -> Str = match x {
  Some(Err(e)) => e, None => "neither", Some(Ok(v)) => v
}
fn main!() -> Unit {
  emit!(pick(Some(Ok("ok"))))
  emit!(pick(Some(Err("err"))))
  emit!(pick(None))
}
"#;
    let (program, catalog, profile) = compile_single(source);
    assert_eq!(
        completed(&program, &catalog, &profile).events(),
        ["ok", "err", "neither"].map(|s| eglur_driver::RuntimeEvent::Emitted(s.into()))
    );
}

#[test]
fn nested_option_match_executes_the_selected_constructor_path() {
    let source = r#"
import std::test::emit!
type Layers = Opt[Opt[i64]]
fn pick(x: Layers, flag: Bool) -> i64 = match x {
  Some(Some(n)) if flag => n,
  Some(None) => 1,
  None => 0,
  Some(Some(_)) => 2,
}
fn main!() -> Unit {
  emit!(to_str(pick(None, true)))
  emit!(to_str(pick(Some(None), true)))
  emit!(to_str(pick(Some(Some(42)), true)))
  emit!(to_str(pick(Some(Some(42)), false)))
}
"#;
    let (program, catalog, profile) = compile_single(source);
    let result = completed(&program, &catalog, &profile);
    assert_eq!(
        result.events(),
        ["0", "1", "42", "2"].map(|s| eglur_driver::RuntimeEvent::Emitted(s.into()))
    );
}

#[test]
fn nested_fallbacks_execute_for_the_remaining_inputs() {
    let source = r#"
import std::test::emit!
enum E { A(i64)
B }
fn pick(x: Opt[Opt[E]]) -> i64 = match x {
  Some(Some(E::A(n))) => n, Some(Some(_)) => 1, _ => 0
}
fn main!() -> Unit {
  emit!(to_str(pick(Some(Some(E::A(42))))))
  emit!(to_str(pick(Some(Some(E::B)))))
  emit!(to_str(pick(Some(None))))
  emit!(to_str(pick(None)))
}
"#;
    let (program, catalog, profile) = compile_single(source);
    let result = completed(&program, &catalog, &profile);
    assert_eq!(
        result.events(),
        ["42", "1", "0", "0"].map(|s| eglur_driver::RuntimeEvent::Emitted(s.into()))
    );
}

#[test]
fn exhaustive_source_enum_match_selects_by_variant_and_guard() {
    let source = r#"
import std::test::emit!
enum Tag { Byte(u8)
End }
fn pick(x: Tag, flag: Bool) -> u8 = match x {
  Tag::Byte(0) if flag => 9,
  Tag::Byte(b) => b,
  Tag::End => 7,
}
fn main!() -> Unit {
  emit!(to_str(pick(Tag::Byte(0), true)))
  emit!(to_str(pick(Tag::Byte(0), false)))
  emit!(to_str(pick(Tag::Byte(42), true)))
  emit!(to_str(pick(Tag::End, true)))
}
"#;
    let (program, catalog, profile) = compile_single(source);
    let result = completed(&program, &catalog, &profile);
    assert_eq!(
        result.events(),
        ["9", "0", "42", "7"].map(|s| eglur_driver::RuntimeEvent::Emitted(s.into()))
    );
}

#[test]
fn exhaustive_u8_match_selects_the_arm_for_every_input() {
    use std::fmt::Write;

    let mut source = String::from("import std::test::emit!\nfn pick(x: u8) -> i64 = match x {\n");
    for value in (u8::MIN..=u8::MAX).rev() {
        writeln!(source, "  {value} => {},", 256 + u16::from(value)).unwrap();
    }
    source.push_str("}\nfn main!() -> Unit {\n");
    for value in u8::MIN..=u8::MAX {
        writeln!(source, "  emit!(to_str(pick({value})))").unwrap();
    }
    source.push_str("}\n");

    let (program, catalog, profile) = compile_single(&source);
    let result = completed(&program, &catalog, &profile);
    let expected: Vec<_> = (256..512)
        .map(|n| eglur_driver::RuntimeEvent::Emitted(n.to_string().into()))
        .collect();
    assert_eq!(result.events(), expected.as_slice());
}

#[test]
fn a_constructor_miss_bypasses_even_a_guard_that_would_return_from_the_function() {
    for (args, number, selected) in [
        ("Some(1), true, false", "1", Some("selected")),
        ("Some(1), false, false", "2", Some("fallthrough")),
        ("None, false, true", "3", Some("miss")),
        ("Some(1), false, true", "99", None),
    ] {
        let source = format!(
            "import std::test::emit!\n\
             fn mark!(label: Str, n: i64) -> i64 {{ emit!(label)\nyield n }}\n\
             fn choose!(input: Opt[i64], flag: Bool, stop: Bool) -> i64 = match input {{\n\
               Some(_) if {{ if stop {{ return 99 }}\nyield flag }} => mark!(\"selected\", 1),\n\
               None => mark!(\"miss\", 3), Some(_) => mark!(\"fallthrough\", 2) }}\n\
             fn main!() -> Res[Str, Str] = Ok(to_str(choose!({args})))\n"
        );
        let (program, catalog, profile) = compile_single(&source);
        let result = completed(&program, &catalog, &profile);
        assert_eq!(ok_str(result.value()), number);
        let events = selected.map(|label| eglur_driver::RuntimeEvent::Emitted(label.into()));
        assert_eq!(result.events(), events.as_slice());
    }
}

#[test]
fn a_stopping_integer_guard_exits_for_its_value_only() {
    for (input, expected) in [
        ("Some(0)", "7"),
        ("Some(1)", "11"),
        ("Some(2)", "12"),
        ("None", "9"),
    ] {
        let source = format!(
            "fn test(n: i64) -> Bool = true\n\
             fn choose(x: Opt[i64]) -> i64 = match x {{\n\
               None => 9, Some(0) if test({{ return 7 }}) => 8, Some(0) => false,\n\
               Some(1) => 11, Some(_) => 12 }}\n\
             fn main!() -> Res[Str, Str] = Ok(to_str(choose({input})))\n"
        );
        let (program, catalog, profile) = compile_single(&source);
        assert_eq!(
            ok_str(completed(&program, &catalog, &profile).value()),
            expected
        );
    }
}

#[test]
fn a_stopping_string_guard_exits_only_for_its_decoded_value() {
    let source = r#"
import std::test::emit!
fn test(n: i64) -> Bool = true
fn pick(s: Str) -> i64 = match s {
  "\u{e9}" if test({ return 7 }) => 1,
  "\u{00e9}" => false,
  "e\u{301}" => 8,
  _ => 9,
}
fn main!() -> Unit {
  emit!(to_str(pick("\u{0000e9}")))
  emit!(to_str(pick("\u{65}\u{301}")))
  emit!(to_str(pick("")))
}
"#;
    let (program, catalog, profile) = compile_single(source);
    let result = completed(&program, &catalog, &profile);
    assert_eq!(
        result.events(),
        ["7", "8", "9"].map(|s| eglur_driver::RuntimeEvent::Emitted(s.into()))
    );
}

#[test]
fn guarded_match_evaluates_the_scrutinee_once_and_only_the_selected_arm() {
    for (guard, expected, event) in [("true", "7", "one"), ("false", "9", "fallback")] {
        let source = format!(
            "import std::test::emit!\nfn mark!(label: Str, value: i64) -> i64 {{ emit!(label)\nyield value }}\nfn main!() -> Res[Str, Str] = Ok(to_str(match mark!(\"scrutinee\", 1) {{ 0 => mark!(\"zero\", 0), 1 if {guard} => mark!(\"one\", 7), _ => mark!(\"fallback\", 9) }}))\n"
        );
        let (program, catalog, profile) = compile_single(&source);
        let result = completed(&program, &catalog, &profile);
        assert_eq!(ok_str(result.value()), expected);
        assert_eq!(
            result.events(),
            [
                eglur_driver::RuntimeEvent::Emitted("scrutinee".into()),
                eglur_driver::RuntimeEvent::Emitted(event.into())
            ]
        );
    }
}
