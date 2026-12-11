use super::{effect_facts, effect_profile, known_summary, single, source_callable};
use eglur_driver::TrustedCatalog;
use eglur_sema::{EffectCategory, FactState, StateScope};

const BUMP: &str = "fn bump!(value: &mut i64) -> Unit { *value = 2\nyield () }\n";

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
