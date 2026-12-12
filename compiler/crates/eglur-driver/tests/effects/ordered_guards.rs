use super::{BUMP, effect_facts, known_summary, match_errors, single, source_callable};
use eglur_driver::{SupportProfile, TrustedCatalog};
use eglur_sema::{EffectCategory, StateScope};

fn assert_guard(source: &str, blame: Option<&str>) {
    if let Some(site) = blame {
        assert_eq!(
            match_errors(source),
            [("MATCH_GUARD_EFFECT".into(), site.into())],
            "{source}"
        );
        return;
    }
    let mut session = single(source);
    let analysis = session
        .resolve(
            &SupportProfile::semantic_core_v1(),
            Some(&TrustedCatalog::first_slice().unwrap()),
        )
        .unwrap();
    let resolution = analysis.resolution().unwrap();
    known_summary(effect_facts(resolution), source_callable(resolution, "f!"));
    let snapshot = session.into_diagnostics(None);
    assert!(
        snapshot.diagnostics().is_empty(),
        "{source}: {:?}",
        snapshot.diagnostics()
    );
}

fn check(decl: &str, ty: &str, body: &str, blame: Option<&str>) {
    let source = format!(
        "{decl}{BUMP}fn f!(target: &mut i64, key: {ty}, flag: Bool) -> Unit {{
            let mut x = 0
            let mut y = 0
            let mut a = &mut x
            let mut b = &mut x
            {body}
        }}\n"
    );
    assert_guard(&source, blame);
}

#[test]
fn wildcard_copies_respect_typed_pattern_identity() {
    for (decl, ty, set, same, miss) in [
        ("", "Bool", "true", "true", "false"),
        ("", "i64", "3", "3", "4"),
        ("", "Str", r#""a""#, r#""\u{61}""#, r#""b""#),
        ("", "f16", "1.0", "1.00048828125", "1.5"),
        ("", "Opt[Bool]", "Some(true)", "Some(true)", "Some(false)"),
        ("", "Opt[i64]", "Some(1)", "Some(_)", "None"),
        ("", "i64", "1 | 3", "1", "2"),
        ("", "i64", "1 | 3", "3", "2"),
        ("enum E { A\n B\n C }\n", "E", "E::A | E::C", "E::A", "E::B"),
        (
            "enum E { A(i64)\n B(i64) }\n",
            "E",
            "E::A(1)",
            "E::A(1)",
            "E::B(1)",
        ),
    ] {
        for (read, blame) in [(miss, None), (same, Some("bump!(b)"))] {
            check(
                decl,
                ty,
                &format!(
                    "match key {{
                {set} if {{ a = target\nyield false }} => (),
                _ if {{ b = a\nyield false }} => (),
                {read} if {{ bump!(b)\nyield false }} => (), _ => () }}"
                ),
                blame,
            );
        }
    }
}

#[test]
fn a_failed_guard_keeps_its_writes_but_not_the_selected_bodys_writes() {
    for (guard, body, blame) in [
        ("target", "&mut x", Some("*a = 3")),
        ("&mut y", "target", None),
    ] {
        check(
            "",
            "Bool",
            &format!(
                "a = target\nmatch key {{
            true if {{ a = {guard}\nyield flag }} => {{ a = {body} }},
            true if {{ *a = 3\nyield false }} => (), _ => () }}"
            ),
            blame,
        );
    }
}

#[test]
fn normal_exits_include_only_selected_bodies_and_restore_outer_forks() {
    for (tail, blame) in [("_ => { a = &mut y }", None), ("_ => ()", Some("bump!(a)"))] {
        check(
            "",
            "Bool",
            &format!(
                "if flag {{
            match key {{
                _ if {{ a = target\nyield false }} => {{ a = &mut x }},
                {tail} }}
            yield ()
        }} else {{ yield () }}
        match key {{ _ if {{ bump!(a)\nyield false }} => (), _ => () }}"
            ),
            blame,
        );
    }
}

#[test]
fn exits_do_not_invent_a_remainder_for_a_closed_domain() {
    for (ty, left, right) in [
        ("Bool", "true", "false"),
        ("Opt[Bool]", "Some(true)", "Some(false)"),
    ] {
        let last = if ty == "Bool" {
            ""
        } else {
            "None => { a = &mut x },"
        };
        check(
            "",
            ty,
            &format!(
                "a = target\nmatch key {{
            {left} if {{ a = &mut x\nyield flag }} => (),
            {right} if {{ a = &mut x\nyield flag }} => (),
            {last} _ => () }}
            match key {{ _ if {{ bump!(a)\nyield false }} => (), _ => () }}"
            ),
            None,
        );
    }
}

#[test]
fn nested_selections_preserve_outer_partitions_and_captured_results() {
    for copy in [
        "b = match flag { true => a, false => &mut y }",
        "match flag { true => { b = a }, false => { b = a } }",
        "if flag { b = a\nyield () } else { yield () }",
    ] {
        for (read, blame) in [("false", None), ("true", Some("bump!(b)"))] {
            check(
                "",
                "Bool",
                &format!(
                    "match key {{
                true if {{ a = target\nyield false }} => (),
                _ if {{ {copy}\nyield false }} => (),
                {read} if {{ bump!(b)\nyield false }} => (), _ => () }}"
                ),
                blame,
            );
        }
    }
}

#[test]
fn escape_and_use_must_overlap() {
    for (escaped, blame) in [("false", None), ("true", Some("bump!(a)"))] {
        check(
            "",
            "Bool",
            &format!(
                "match key {{
            true if {{ a = &mut y\nyield false }} => (),
            {escaped} if {{ let exposed = {{ yield &mut y }}\nyield false }} => (),
            _ if {{ bump!(a)\nyield false }} => (), _ => () }}"
            ),
            blame,
        );
    }
}

#[test]
fn a_return_exposes_its_operand_but_does_not_supply_an_alias_at_the_join() {
    for (operand, blame) in [("0", None), ("x", Some("bump!(a)"))] {
        let source = format!(
            "{BUMP}fn f!(key: Bool, target: &mut i64) -> i64 {{
                let mut x = 0
                let mut a = &mut x
                match key {{ true => {{ a = target\nreturn {operand} }}, false => () }}
                match key {{ _ if {{ bump!(a)\nyield false }} => (), _ => () }}
                return 0
            }}"
        );
        assert_guard(&source, blame);
    }
}

#[test]
fn changing_the_scrutinee_does_not_change_which_guard_follows() {
    for (read, blame) in [("false", None), ("true", Some("bump!(a)"))] {
        check(
            "",
            "Bool",
            &format!(
                "let mut subject = key
                match subject {{
                    true if {{ a = target\nsubject = false\nyield false }} => (),
                    {read} if {{ bump!(a)\nyield false }} => (), _ => () }}"
            ),
            blame,
        );
    }
}

#[test]
fn a_pattern_binds_the_original_reference_not_the_reassigned_scrutinee() {
    for (before, after, blame) in [
        ("&mut x", "target", None),
        ("target", "&mut x", Some("bump!(saved)")),
    ] {
        check(
            "",
            "Bool",
            &format!(
                "a = {before}
                match a {{
                    _ if {{ a = {after}\nyield false }} => (),
                    saved if {{ bump!(saved)\nyield false }} => (), _ => () }}"
            ),
            blame,
        );
    }
}

#[test]
fn effects_of_a_later_body_use_the_failed_guards_referent() {
    let catalog = TrustedCatalog::first_slice().unwrap();
    for read in ["true", "false"] {
        let source = format!(
            "fn f!(target: &mut i64, key: Bool) -> Unit {{
                let mut x = 0
                let mut a = &mut x
                match key {{
                    true if {{ a = target\nyield false }} => (),
                    {read} => {{ *a = 1 }}, _ => () }}
            }}"
        );
        let mut session = single(&source);
        let analysis = session
            .resolve(&SupportProfile::semantic_core_v1(), Some(&catalog))
            .unwrap();
        let resolution = analysis.resolution().unwrap();
        let summary = known_summary(effect_facts(resolution), source_callable(resolution, "f!"));
        if read == "true" {
            assert_eq!(summary.categories(), [EffectCategory::State]);
            assert_eq!(summary.state_scope(), StateScope::Localizable);
        } else {
            assert!(summary.is_pure(), "{summary:?}");
        }
        assert!(session.into_diagnostics(None).diagnostics().is_empty());
    }
}

#[test]
fn composite_tests_retain_both_hit_and_miss() {
    for (init, to, read) in [
        ("&mut x", "target", "(_, true)"),
        ("target", "&mut x", "(_, true)"),
        // The flat partition does not prove disjoint tuple projections.
        ("&mut x", "target", "(false, _)"),
    ] {
        check(
            "",
            "(Bool, Bool)",
            &format!(
                "a = {init}\nmatch key {{
            (true, _) if {{ a = {to}\nyield false }} => (),
            {read} if {{ bump!(a)\nyield false }} => (), _ => () }}"
            ),
            Some("bump!(a)"),
        );
    }
}

#[test]
fn an_unguarded_hit_retires_only_its_part_of_the_subject() {
    for (retired, blame) in [("Some(true)", None), ("None", Some("bump!(b)"))] {
        check(
            "",
            "Opt[Bool]",
            &format!(
                "match key {{
                    Some(true) if {{ a = target\nyield false }} => (),
                    {retired} => (),
                    _ if {{ b = a\nyield false }} => (),
                    _ if {{ bump!(b)\nyield false }} => (), _ => () }}"
            ),
            blame,
        );
    }
}
