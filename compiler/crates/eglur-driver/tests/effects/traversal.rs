use super::{effect_facts, effect_profile, known_summary, single, source_callable};
use eglur_driver::TrustedCatalog;
use eglur_sema::{EffectCategory, FactState, StateScope};

const BUMP: &str = "fn bump!(value: &mut i64) -> Unit { *value = 2\nyield () }\n";
const SET: &str = "fn set!(x: &mut i64, value: i64) -> Unit { *x = value }\n";

#[path = "ordered_guards.rs"]
mod ordered_guards;

fn match_errors(source: &str) -> Vec<(String, String)> {
    let catalog = TrustedCatalog::first_slice().unwrap();
    let mut session = single(source);
    session
        .resolve(
            &eglur_driver::SupportProfile::semantic_core_v1(),
            Some(&catalog),
        )
        .unwrap();
    session
        .into_diagnostics(None)
        .diagnostics()
        .iter()
        .map(|d| {
            let range = d.primary_span().as_source().unwrap().file_span().range();
            (
                d.code().as_str().to_owned(),
                source[range.start().as_usize()..range.end().as_usize()]
                    .trim()
                    .to_owned(),
            )
        })
        .collect()
}

#[test]
fn guard_effects_precede_coverage_in_both_caller_contexts() {
    for caller in ["choose!", "choose"] {
        for (before, after) in [("", ", _ => 2"), ("", ""), ("_ => 2, ", "")] {
            let source = format!(
                "import std::io::print!\nfn {caller}(x: Opt[i64]) -> i64 {{\n\
                 let y = match x {{ {before}Some(v) if {{ print!(\"x\")\nyield true }} => v{after} }}\n\
                 yield y\n}}\n"
            );
            assert_eq!(
                match_errors(&source),
                [("MATCH_GUARD_EFFECT".into(), "print!(\"x\")".into())],
                "{source}"
            );
        }
    }
}

#[test]
fn nested_guard_scope_includes_inner_arm_values_but_not_its_own_arm_value() {
    let source = "import std::test::emit!\n\
        fn log!(s: Str) -> Bool { emit!(s)\nyield true }\n\
        fn f!(x: Bool) -> Bool = match log!(\"scrutinee\") {\n\
        _ if (match x { _ if true => log!(\"guard\"), _ => false }) => log!(\"arm\"),\n\
        _ => log!(\"other\") }\n";
    assert_eq!(
        match_errors(source),
        [("MATCH_GUARD_EFFECT".into(), "log!(\"guard\")".into())]
    );
}

#[test]
fn guard_mutations_use_the_resolved_storage_roots() {
    for operation in ["bump!(alias)", "*alias = 2"] {
        for root in ["&mut local", "target"] {
            let source = format!(
                "{BUMP}fn f!(target: &mut i64) -> Bool {{\nlet mut local = 1\nlet alias = {root}\n\
                 yield match true {{ _ if {{ {operation}\nyield true }} => true, _ => false }}\n}}\n"
            );
            let errors = match_errors(&source);
            if root == "target" {
                assert_eq!(
                    errors,
                    [("MATCH_GUARD_EFFECT".into(), operation.into())],
                    "{source}"
                );
            } else {
                assert!(errors.is_empty(), "{source}: {errors:?}");
            }
        }
    }
}

#[test]
fn guard_writes_use_the_place_selected_before_rebinding() {
    for (initial, replacement) in [("target", "&mut local"), ("&mut local", "target")] {
        let rhs = format!("{{ alias = {replacement}\nyield 3 }}");
        for (operation, referent) in [
            (format!("set!(alias, {rhs})"), initial),
            (format!("((set!))(&mut *alias, {rhs})"), initial),
            (format!("set!(x=alias, value={rhs})"), initial),
            (format!("set!(value={rhs}, x=alias)"), replacement),
            (format!("*alias = {rhs}"), initial),
        ] {
            let source = format!(
                "{SET}fn f!(target: &mut i64) -> Unit {{\n\
                 let mut local = 0\nlet mut alias = {initial}\n\
                 match true {{ _ if {{ {operation}\nyield false }} => (), _ => () }}\n}}\n"
            );
            let errors = match_errors(&source);
            if referent == "target" {
                assert_eq!(
                    errors,
                    [("MATCH_GUARD_EFFECT".into(), operation)],
                    "{source}"
                );
            } else {
                assert!(errors.is_empty(), "{source}: {errors:?}");
            }
        }
    }
}

#[test]
fn named_mutable_arguments_can_capture_different_places_from_the_same_alias() {
    let operation = "both!(second=alias, value={ alias = &mut local\nyield 3 }, first=alias)";
    let source = format!(
        "fn both!(first: &mut i64, value: i64, second: &mut i64) -> Unit {{\n\
         *first = value\n*second = value\n}}\n\
         fn f!(target: &mut i64) -> Unit {{\nlet mut local = 0\nlet mut alias = target\n\
         match true {{ _ if {{ {operation}\nyield false }} => (), _ => () }}\n}}\n"
    );
    assert_eq!(
        match_errors(&source),
        [("MATCH_GUARD_EFFECT".into(), operation.into())]
    );
}

#[test]
fn mutable_receivers_and_nested_arguments_keep_independent_places() {
    let operation = "((alias.set!))({ set!(&mut n, 4)\nalias = &mut local\nyield 3 })";
    let source = format!(
        "{SET}struct Counter {{\nfield mut value: i64\n\
         fn set!(self: &mut Self, value: i64) -> Unit {{ self.value = value }}\n}}\n\
         fn f!(target: &mut Counter) -> Unit {{\n\
         let mut n = 0\nlet mut local = Counter {{ value: 0 }}\nlet mut alias = target\n\
         match true {{ true if {{ {operation}\nyield false }} => () }}\n}}\n"
    );
    assert_eq!(
        match_errors(&source),
        [("MATCH_GUARD_EFFECT".into(), operation.into())]
    );
}

#[test]
fn assignment_and_call_summaries_use_the_original_referent() {
    let catalog = TrustedCatalog::first_slice().unwrap();
    for (initial, replacement) in [("&mut local", "target"), ("target", "&mut local")] {
        let rhs = format!("{{ alias = {replacement}\nyield 3 }}");
        for operation in [format!("*alias = {rhs}"), format!("set!(alias, {rhs})")] {
            let source = format!(
                "{SET}fn f!(target: &mut i64) -> Unit {{\n\
                 let mut local = 0\nlet mut alias = {initial}\n{operation}\n}}\n"
            );
            let mut session = single(&source);
            let analysis = session.resolve(&effect_profile(), Some(&catalog)).unwrap();
            let resolution = analysis.resolution().unwrap();
            let summary =
                known_summary(effect_facts(resolution), source_callable(resolution, "f!"));
            if initial == "target" {
                assert_eq!(summary.categories(), [EffectCategory::State], "{source}");
                assert_eq!(summary.state_scope(), StateScope::Localizable, "{source}");
            } else {
                assert!(summary.is_pure(), "{source}: {summary:?}");
            }
            assert!(session.into_diagnostics(None).diagnostics().is_empty());
        }
    }
}

#[test]
fn later_operands_can_still_expose_the_original_place() {
    for operation in [
        "set!(alias, { alias = &mut other\nyield local })",
        "*alias = { alias = &mut other\nyield local }",
    ] {
        let source = format!(
            "{SET}fn f!() -> Unit {{\nlet mut local = 0\nlet mut other = 0\nlet mut alias = &mut local\n\
             match true {{ _ if {{ {operation}\nyield false }} => (), _ => () }}\n}}\n"
        );
        assert_eq!(
            match_errors(&source),
            [("MATCH_GUARD_EFFECT".into(), operation.into())],
            "{source}"
        );
    }
}

#[test]
fn failed_dispatch_keeps_argument_effects_during_coverage_recovery() {
    let operation =
        "bounded!(alias, { set!(alias, { alias = &mut local\nyield 3 })\nyield Plain {} })";
    let source = format!(
        "{SET}trait Mark {{}}\nstruct Plain {{}}\n\
         fn bounded![T: Mark](x: &mut i64, value: T) -> Unit {{ *x = 1 }}\n\
         fn f!(target: &mut i64) -> Unit {{\nlet mut local = 0\nlet mut alias = target\n\
         match true {{ true if {{ {operation}\nyield false }} => () }}\n}}\n"
    );
    assert_eq!(
        match_errors(&source),
        [
            ("TRAIT_BOUND_NOT_SATISFIED".into(), operation.into()),
            (
                "MATCH_GUARD_EFFECT".into(),
                "set!(alias, { alias = &mut local\nyield 3 })".into()
            ),
        ]
    );
}

#[test]
fn a_guard_failure_only_supersedes_its_own_match_coverage() {
    let source = "import std::test::emit!\nfn f!(x: Bool) -> Unit {\n\
        match x { true if { emit!(\"x\")\nyield true } => () }\n\
        match x { false => () }\n}\n";
    assert_eq!(
        match_errors(source),
        [
            ("MATCH_GUARD_EFFECT".into(), "emit!(\"x\")".into()),
            ("MATCH_NON_EXHAUSTIVE".into(), "false".into()),
        ]
    );
}

#[test]
fn coverage_recovery_uses_only_resolved_bindings_and_writable_places() {
    let source = "import std::test::emit!\nfn f!(x: Bool) -> Unit {\n\
        let s = true\nlet s = { let skipped = false\nyield skipped }\n\
        match x { true if { emit!(\"x\")\nyield true } => () }\n\
        match x { _ if { 1 = 2\nyield true } => (), _ => () }\n}\n";
    assert_eq!(
        match_errors(source),
        [
            ("LOCAL_BINDING_REDECLARATION".into(), "s".into()),
            ("MATCH_GUARD_EFFECT".into(), "emit!(\"x\")".into()),
            ("ASSIGN_TARGET_NOT_ASSIGNABLE".into(), "1 = 2".into()),
        ]
    );
}

#[test]
fn coverage_recovery_does_not_publish_an_effect_summary() {
    let source = "import std::test::emit!\n\
        fn bad(x: Bool) -> Unit = match x { true => emit!(\"x\") }\n\
        fn caller() -> Unit = bad(true)\n";
    let mut session = single(source);
    let catalog = TrustedCatalog::first_slice().unwrap();
    let analysis = session.resolve(&effect_profile(), Some(&catalog)).unwrap();
    let resolution = analysis.resolution().unwrap();
    let facts = effect_facts(resolution);
    for name in ["bad", "caller"] {
        assert!(matches!(
            facts.source_summary(source_callable(resolution, name)),
            FactState::Poisoned(_)
        ));
    }
    let snapshot = session.into_diagnostics(None);
    let [d] = snapshot.diagnostics() else {
        panic!("{snapshot:?}")
    };
    assert_eq!(d.code().as_str(), "EFFECT_VIOLATION");
    assert_eq!(d.data()["caller"], "bad".into());
}

#[test]
fn a_bang_guard_without_mutable_arguments_needs_no_recursive_summary() {
    let source = "fn f!(x: Bool) -> Bool = match x { true if f!(false) => true, false => false }\n";
    assert_eq!(
        match_errors(source),
        [("MATCH_GUARD_EFFECT".into(), "f!(false)".into())]
    );
}

#[test]
fn parser_budgeted_groups_keep_known_effects_on_the_default_stack() {
    let source = format!(
        "fn f(x: i64) -> i64 = {}x{}\n",
        "(".repeat(255),
        ")".repeat(255),
    );
    let mut session = single(&source);
    let catalog = TrustedCatalog::first_slice().unwrap();
    let analysis = session.resolve(&effect_profile(), Some(&catalog)).unwrap();
    let resolution = analysis.resolution().unwrap();
    assert!(known_summary(effect_facts(resolution), source_callable(resolution, "f")).is_pure());
    assert!(session.into_diagnostics(None).diagnostics().is_empty());
}

#[test]
fn deep_grouped_mutable_paths_preserve_localization() {
    let source = format!(
        "{BUMP}fn f() -> i64 {{ let mut value = 1\nbump!(&mut {}value{})\nyield value }}\n",
        "(".repeat(250),
        ")".repeat(250),
    );
    let mut session = single(&source);
    let catalog = TrustedCatalog::first_slice().unwrap();
    let analysis = session.resolve(&effect_profile(), Some(&catalog)).unwrap();
    let resolution = analysis.resolution().unwrap();
    let facts = effect_facts(resolution);
    assert_eq!(
        known_summary(facts, source_callable(resolution, "bump!")).categories(),
        [EffectCategory::State]
    );
    assert!(known_summary(facts, source_callable(resolution, "f")).is_pure());
    assert!(session.into_diagnostics(None).diagnostics().is_empty());
}

#[test]
fn nested_branch_joins_keep_aliases_from_every_path() {
    let catalog = TrustedCatalog::first_slice().unwrap();
    for (then_value, else_value, pure) in [
        ("target", "&mut local", false),
        ("&mut local", "target", false),
        ("&mut local", "&mut local", true),
    ] {
        let source = format!(
            "{BUMP}fn f!(flag: Bool, target: &mut i64) -> Unit {{\nlet mut local = 0\nlet mut alias = &mut local\nif flag {{ if flag {{ alias = {then_value}\nyield () }} else {{ yield () }}\nyield () }} else {{ alias = {else_value}\nyield () }}\nbump!(alias)\nyield () }}\n",
        );
        let mut session = single(&source);
        let analysis = session.resolve(&effect_profile(), Some(&catalog)).unwrap();
        let resolution = analysis.resolution().unwrap();
        let summary = known_summary(effect_facts(resolution), source_callable(resolution, "f!"));
        assert_eq!(summary.is_pure(), pure);
        if !pure {
            assert_eq!(summary.categories(), [EffectCategory::State]);
            assert_eq!(summary.state_scope(), StateScope::Localizable);
        }
        assert!(session.into_diagnostics(None).diagnostics().is_empty());
    }
}

#[test]
fn match_aliases_precede_guard_and_arm_effects() {
    let source = format!(
        "{BUMP}fn f!(flag: Bool, target: &mut i64) -> Unit = match target {{ alias if flag => {{ bump!(alias)\nyield () }}, alias => {{ if flag {{ bump!(alias)\nyield () }} else {{ yield () }}\nyield () }} }}\n",
    );
    let mut session = single(&source);
    let catalog = TrustedCatalog::first_slice().unwrap();
    let analysis = session.resolve(&effect_profile(), Some(&catalog)).unwrap();
    let resolution = analysis.resolution().unwrap();
    let summary = known_summary(effect_facts(resolution), source_callable(resolution, "f!"));
    assert_eq!(summary.categories(), [EffectCategory::State]);
    assert_eq!(summary.state_scope(), StateScope::Localizable);
    assert!(session.into_diagnostics(None).diagnostics().is_empty());
}

#[test]
fn match_result_keeps_referents_of_its_arm_bindings() {
    let source = format!(
        "{BUMP}{}",
        r#"
        fn f!(flag: Bool, target: &mut i64) -> Unit {
            let selected = match target { first if flag => first, second => second }
            bump!(selected)
            yield ()
        }
    "#
    );
    let mut session = single(&source);
    let catalog = TrustedCatalog::first_slice().unwrap();
    let analysis = session.resolve(&effect_profile(), Some(&catalog)).unwrap();
    let resolution = analysis.resolution().unwrap();
    let summary = known_summary(effect_facts(resolution), source_callable(resolution, "f!"));
    assert_eq!(summary.categories(), [EffectCategory::State]);
    assert_eq!(summary.state_scope(), StateScope::Localizable);
    assert!(session.into_diagnostics(None).diagnostics().is_empty());
}

#[test]
fn copies_keep_their_roots_when_a_join_extends_the_original() {
    let source = format!(
        "{BUMP}{}",
        r#"
        fn f!(flag: Bool, target: &mut i64) -> Unit {
            let mut x = 0
            let mut y = 0
            let mut alias = &mut x
            if flag { alias = &mut y
                yield () }
            let saved = alias
            bump!(alias)
            if flag { alias = target
                yield () }
            match flag {
                _ if { bump!(saved)
                    bump!(alias)
                    yield false } => (),
                _ => () }
        }
    "#
    );
    assert_eq!(
        match_errors(&source),
        [("MATCH_GUARD_EFFECT".into(), "bump!(alias)".into())]
    );
}

#[test]
fn shared_aliases_follow_each_arms_escapes_and_their_join() {
    let source = format!(
        "{BUMP}{}",
        r#"
        fn f(flag: Bool) -> Unit {
            let mut x = 0
            let mut y = 0
            let mut other = 0
            let mut alias = &mut x
            if flag { alias = &mut y
                yield () }
            let saved = alias
            bump!(alias)
            if flag {
                let n = { yield y }
                bump!(saved)
                yield ()
            } else {
                let n = { yield other }
                bump!(alias)
                yield ()
            }
            *alias = 1
        }
    "#
    );
    assert_eq!(
        match_errors(&source),
        [
            ("EFFECT_VIOLATION".into(), "bump!(saved)".into()),
            ("EFFECT_VIOLATION".into(), "*alias = 1".into()),
        ]
    );
}

#[test]
fn escaping_in_one_arm_affects_the_join_but_not_its_sibling() {
    let source = format!(
        "{BUMP}{}",
        r#"
        fn f(flag: Bool) -> i64 {
            let mut value = 0
            if flag { return value } else {
                bump!(&mut value)
                yield ()
            }
            bump!(&mut value)
            return 0
        }
    "#
    );
    let mut session = single(&source);
    let catalog = TrustedCatalog::first_slice().unwrap();
    session.resolve(&effect_profile(), Some(&catalog)).unwrap();
    let snapshot = session.into_diagnostics(None);
    let [diagnostic] = snapshot.diagnostics() else {
        panic!(
            "expected only the post-join call to fail: {:?}",
            snapshot.diagnostics()
        );
    };
    assert_eq!(diagnostic.code().as_str(), "EFFECT_VIOLATION");
    let range = diagnostic
        .primary_span()
        .as_source()
        .unwrap()
        .file_span()
        .range();
    let final_call = source.rfind("bump!(&mut value)").unwrap();
    assert!((range.start().as_usize()..range.end().as_usize()).contains(&final_call));
}

#[test]
fn replacing_an_alias_after_a_nested_join_restores_the_outer_entry() {
    let source = format!(
        "{BUMP}{}",
        r#"
        fn f!(flag: Bool, target: &mut i64) -> Unit {
            let mut value = 0
            let mut selected = &mut value
            if flag {
                if flag { selected = target
                    yield () }
                selected = &mut value
                yield ()
            } else {
                bump!(selected)
                yield ()
            }
            bump!(selected)
            yield ()
        }
    "#
    );
    let mut session = single(&source);
    let catalog = TrustedCatalog::first_slice().unwrap();
    let analysis = session.resolve(&effect_profile(), Some(&catalog)).unwrap();
    let resolution = analysis.resolution().unwrap();
    assert!(known_summary(effect_facts(resolution), source_callable(resolution, "f!")).is_pure());
    assert!(session.into_diagnostics(None).diagnostics().is_empty());
}
