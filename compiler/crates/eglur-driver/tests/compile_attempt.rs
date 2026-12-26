use eglur_driver::{
    CompileAttempt, CompileAttemptError, CompileDisposition, CompilerSession, FileSetRequest,
    ProgramMode, SessionOptions, SupportProfile, SupportProfileId, SupportSchemaVersion, ToolLimit,
    TrustedCatalog,
};
use eglur_sema::{
    CompileCapability, DeclarationKind, DeclarationSignature, EffectSummary, FactState,
    PhaseProduct, ResolveCapability, TypecheckCapability,
};
use serde_json::Value;

fn full_profile() -> SupportProfile {
    SupportProfile::compile_only(
        SupportSchemaVersion::V1,
        SupportProfileId::new("attempt-full-v1").unwrap(),
        [
            CompileCapability::Resolve(ResolveCapability::CollectDeclarations),
            CompileCapability::Resolve(ResolveCapability::ResolveFileSetImports),
            CompileCapability::Resolve(ResolveCapability::ResolveLexicalValues),
            CompileCapability::Resolve(ResolveCapability::ResolveModuleValues),
            CompileCapability::Resolve(ResolveCapability::ResolveQualifiedValues),
            CompileCapability::Resolve(ResolveCapability::ResolvePatternScopes),
            CompileCapability::Resolve(ResolveCapability::ResolveTrustedExternalNames),
            CompileCapability::Typecheck(TypecheckCapability::ResolveDeclarationSignatures),
            CompileCapability::Typecheck(TypecheckCapability::ResolveTraitEnvironment),
            CompileCapability::Typecheck(TypecheckCapability::CheckBodies),
            CompileCapability::Typecheck(TypecheckCapability::ResolveMembers),
            CompileCapability::Typecheck(TypecheckCapability::ResolveMethods),
            CompileCapability::Typecheck(TypecheckCapability::ResolveTrustedInherentMethods),
            CompileCapability::Typecheck(TypecheckCapability::ResolveOverloads),
            CompileCapability::Typecheck(TypecheckCapability::AnalyzeInhabitance),
            CompileCapability::Typecheck(TypecheckCapability::CheckFailureFlow),
            CompileCapability::Typecheck(
                TypecheckCapability::CheckSelectedCheckedIntegerArithmetic,
            ),
            CompileCapability::Typecheck(TypecheckCapability::CheckBranching),
            CompileCapability::Typecheck(TypecheckCapability::CheckOwnershipFlow),
            CompileCapability::Typecheck(TypecheckCapability::ResolveTraitEvidence),
            CompileCapability::Typecheck(TypecheckCapability::ComputeEffectSummaries),
        ],
    )
    .unwrap()
}

fn minimal_profile() -> SupportProfile {
    SupportProfile::compile_only(
        SupportSchemaVersion::V1,
        SupportProfileId::new("attempt-minimal-v1").unwrap(),
        [CompileCapability::Resolve(
            ResolveCapability::CollectDeclarations,
        )],
    )
    .unwrap()
}

fn attempt(source: &str, profile: &SupportProfile, limit: Option<ToolLimit>) -> CompileAttempt {
    let mut session = CompilerSession::build(
        FileSetRequest::single("main.eglur", source.as_bytes().to_vec()).unwrap(),
        SessionOptions::new(true),
    )
    .unwrap();
    session
        .resolve_for(ProgramMode::Executable, profile, None)
        .unwrap();
    CompileAttempt::finalize(session.seal(None).unwrap(), limit).unwrap()
}

#[test]
fn conclusive_attempts_are_the_only_compiler_results() {
    let succeeded = attempt("fn main!() -> Unit = ()\n", &full_profile(), None);
    let result = succeeded.compiler_result().unwrap();
    let payload: Value = serde_json::from_str(&result.to_json().unwrap()).unwrap();
    assert_eq!(succeeded.disposition(), CompileDisposition::Succeeded);
    assert!(result.succeeded());
    assert_eq!(result.exit_status(), 0);
    assert_eq!(payload["kind"], "eglur_compile_result");
    assert_eq!(payload["schema_version"], "0.1");
    assert_eq!(payload["outcome"], serde_json::json!({"kind": "succeeded"}));
    assert!(succeeded.development_attempt().is_none());

    let rejected = attempt("fn main() -> Unit = ()\n", &full_profile(), None);
    let result = rejected.compiler_result().unwrap();
    let payload: Value = serde_json::from_str(&result.to_json().unwrap()).unwrap();
    assert_eq!(rejected.disposition(), CompileDisposition::Rejected);
    assert!(!result.succeeded());
    assert_eq!(result.exit_status(), 1);
    assert_eq!(
        payload["outcome"]["primary_diagnostic"]["code"],
        "PROGRAM_ENTRY_MISSING"
    );
    assert_eq!(
        payload["outcome"]["primary_diagnostic"]["severity"],
        "error"
    );
}

#[test]
fn missing_capability_precedes_and_preserves_source_errors() {
    let unsupported = attempt("fn main!() -> Unit =\n", &minimal_profile(), None);
    assert_eq!(unsupported.disposition(), CompileDisposition::Unsupported);
    assert!(matches!(
        unsupported.compiler_result(),
        Err(CompileAttemptError::Inconclusive(
            CompileDisposition::Unsupported
        ))
    ));
    assert!(unsupported.render_human().contains("error["));
    assert!(unsupported.render_human().contains("tool unsupported:"));

    let payload: Value =
        serde_json::from_str(&unsupported.development_attempt().unwrap().to_json()).unwrap();
    assert_eq!(payload["kind"], "eglur_compile_attempt");
    assert_eq!(payload["disposition"], "unsupported");
    assert!(!payload["diagnostics"].as_array().unwrap().is_empty());
    assert!(
        payload["capability_trace"]
            .as_array()
            .unwrap()
            .iter()
            .any(|entry| entry["disposition"] == "missing")
    );
}

#[test]
fn tool_limit_precedes_rejection_and_missing_capability() {
    for (source, profile) in [
        ("fn main() -> Unit = ()\n", full_profile()),
        ("fn main!() -> Unit = ()\n", minimal_profile()),
    ] {
        let limited = attempt(source, &profile, ToolLimit::new("driver.wall_clock_budget"));
        assert_eq!(limited.disposition(), CompileDisposition::ToolLimitExceeded);
        assert!(limited.compiler_result().is_err());
        let payload: Value =
            serde_json::from_str(&limited.development_attempt().unwrap().to_json()).unwrap();
        assert_eq!(payload["disposition"], "tool_limit_exceeded");
        assert_eq!(payload["tool_limit"]["key"], "driver.wall_clock_budget");
    }
}

#[test]
fn development_projection_retains_profile_and_phase_observations() {
    let unsupported = attempt("fn main!() -> Unit = ()\n", &minimal_profile(), None);
    let payload: Value =
        serde_json::from_str(&unsupported.development_attempt().unwrap().to_json()).unwrap();

    assert_eq!(payload["mode"], "executable");
    assert_eq!(payload["support"]["profile"], "attempt-minimal-v1");
    assert!(!payload["observations"].as_array().unwrap().is_empty());
    for invalid in [
        "",
        ".budget",
        "driver..budget",
        "Driver.budget",
        "driver budget",
    ] {
        assert!(ToolLimit::new(invalid).is_none(), "accepted {invalid:?}");
    }
}

#[test]
fn unused_extern_has_a_signature_but_no_body_to_check() {
    let source = concat!(
        "extern \"C\" fn c_flag(value: Bool) -> Bool\n",
        "fn run(c_flag: Fn(Bool) -> Bool) -> Bool = c_flag(true)\n",
        "fn main!() -> Unit = ()\n",
    );
    let result = attempt(source, &full_profile(), None);
    let CompileAttempt::Succeeded(success) = &result else {
        panic!("{}", result.render_human());
    };
    let resolution = success.checked_program().resolution();
    let id = resolution
        .declarations()
        .modules()
        .flat_map(|module| module.declarations())
        .find(|declaration| declaration.kind() == DeclarationKind::ExternFunction)
        .unwrap()
        .id();
    assert!(matches!(
        resolution.signatures().source_declaration(id),
        FactState::Known(DeclarationSignature::Callable(_))
    ));
    assert!(matches!(
        resolution.body_types().body(id),
        FactState::NotApplicable
    ));
    let PhaseProduct::Performed(effects) = resolution.effect_facts() else {
        panic!("missing effect analysis");
    };
    assert!(matches!(
        effects.source_summary(id),
        FactState::Known(EffectSummary::Unknown)
    ));
}

#[test]
fn unused_extern_does_not_mask_source_errors() {
    for (source, expected) in [
        (
            "extern \"system\" fn bad() -> Unit",
            "EXTERN_ABI_UNSUPPORTED",
        ),
        (
            "pub extern \"C\" fn bad() -> Unit",
            "EXTERN_VISIBILITY_FORBIDDEN",
        ),
        (
            "extern \"C\" fn bad(x: Unit) -> Unit",
            "EXTERN_SIGNATURE_UNSUPPORTED",
        ),
        (
            "extern \"C\" fn ok() -> Unit\nfn wrong() -> Bool = 1",
            "RETURN_TYPE_MISMATCH",
        ),
    ] {
        let source = format!("{source}\nfn main!() -> Unit = ()\n");
        let result = attempt(&source, &full_profile(), None);
        let CompileAttempt::Rejected(rejected) = &result else {
            panic!("{source}: {}", result.render_human());
        };
        assert_eq!(
            rejected.errors().first_error().code().as_str(),
            expected,
            "{source}"
        );
    }
}

#[test]
fn extern_operations_cannot_be_checked_as_ordinary_calls_or_values() {
    for expression in [
        "foreign()",
        "foreign(z=1)",
        "(foreign)()",
        "accept(foreign)",
        "unsafe { foreign() }",
    ] {
        let source = format!(
            "extern \"C\" fn foreign() -> Unit\n\
             fn accept(f: Fn() -> Unit) -> Unit = ()\n\
             fn main!() -> Unit = {expression}\n"
        );
        let result = attempt(&source, &full_profile(), None);
        let CompileAttempt::Unsupported(unsupported) = &result else {
            panic!("{expression}: {}", result.render_human());
        };
        assert!(
            unsupported
                .trace()
                .trace()
                .missing()
                .map(|entry| entry.capability())
                .eq([CompileCapability::Typecheck(
                    TypecheckCapability::CheckUnsafeExpressions
                )]),
            "{expression}: {}",
            result.render_human()
        );
        assert!(
            unsupported.diagnostics().diagnostics().is_empty(),
            "{expression}: {}",
            result.render_human()
        );
    }
}

#[test]
fn extern_refusal_preserves_independent_diagnostics() {
    let source = concat!(
        "fn main!() -> Unit = foreign()\n",
        "extern \"C\" fn foreign() -> Unit\n",
        "fn typo() -> Unit = missing\n",
    );
    let mut session = CompilerSession::build(
        FileSetRequest::single("main.eglur", source.as_bytes().to_vec()).unwrap(),
        SessionOptions::default(),
    )
    .unwrap();
    session
        .resolve_for(
            ProgramMode::Executable,
            &SupportProfile::semantic_core_v1(),
            Some(&TrustedCatalog::first_slice().unwrap()),
        )
        .unwrap();
    let result = CompileAttempt::finalize(session.seal(None).unwrap(), None).unwrap();
    let CompileAttempt::Unsupported(unsupported) = &result else {
        panic!("{}", result.render_human());
    };
    assert!(
        unsupported
            .diagnostics()
            .diagnostics()
            .iter()
            .map(|diagnostic| diagnostic.code().as_str())
            .eq(["NAME_NOT_FOUND"])
    );
}

#[test]
fn grouped_dynamic_callees_remain_explicitly_unsupported() {
    for expression in [
        "({ || () })()",
        "(({ || () }))()",
        "({ yield { || () } })()",
    ] {
        let unsupported = attempt(
            &format!("fn main!() -> Unit = {expression}\n"),
            &full_profile(),
            None,
        );
        assert_eq!(
            unsupported.disposition(),
            CompileDisposition::Unsupported,
            "{expression}"
        );
        assert!(matches!(
            unsupported.compiler_result(),
            Err(CompileAttemptError::Inconclusive(
                CompileDisposition::Unsupported
            ))
        ));
        let payload: Value =
            serde_json::from_str(&unsupported.development_attempt().unwrap().to_json()).unwrap();
        assert!(
            payload["diagnostics"].as_array().unwrap().is_empty(),
            "{payload}"
        );
        assert!(
            payload["capability_trace"]
                .as_array()
                .unwrap()
                .iter()
                .any(|entry| entry["capability"] == "typecheck.closures"
                    && entry["disposition"] == "missing"),
            "{payload}"
        );
    }
}

#[test]
fn direct_and_postfix_callee_holes_remain_explicitly_unsupported() {
    for expression in [
        "_(1)",
        "1.then(_)",
        "_(1, 2)",
        "(1, 2).apply(_)",
        "_ { || 1 }",
        "(_)(1)",
        "((_))(1)",
        "1.then((_))",
        "((1, 2)).apply((_))",
        "(_) { || 1 }",
    ] {
        let source = format!("fn main!() -> Unit {{\nlet partial = {expression}\nyield ()\n}}\n");
        let mut session = CompilerSession::build(
            FileSetRequest::single("main.eglur", source.into_bytes()).unwrap(),
            SessionOptions::new(true),
        )
        .unwrap();
        session
            .resolve_for(ProgramMode::Executable, &full_profile(), None)
            .unwrap();
        let sealed = session
            .seal(None)
            .unwrap_or_else(|error| panic!("{expression}: {error:?}"));
        assert!(sealed.checked_program().is_none(), "{expression}");

        let unsupported = CompileAttempt::finalize(sealed, None).unwrap();
        assert_eq!(
            unsupported.disposition(),
            CompileDisposition::Unsupported,
            "{expression}"
        );
        assert!(matches!(
            unsupported.compiler_result(),
            Err(CompileAttemptError::Inconclusive(
                CompileDisposition::Unsupported
            ))
        ));

        let payload: Value =
            serde_json::from_str(&unsupported.development_attempt().unwrap().to_json()).unwrap();
        assert!(
            payload["diagnostics"].as_array().unwrap().is_empty(),
            "{payload}"
        );
        assert!(
            payload["capability_trace"]
                .as_array()
                .unwrap()
                .iter()
                .any(|entry| {
                    entry["capability"] == "typecheck.closures" && entry["disposition"] == "missing"
                }),
            "{payload}"
        );
    }
}
