use super::*;
use crate::{
    CompileAttempt, CompileDisposition, CompilerSession, FileSetRequest, ProgramMode,
    SessionOptions, SupportProfile,
};
use eglur_sema::{CompileCapability, TrustedEnumField, TypecheckCapability};

const CHOICE: &str = "std::test::Choice";

fn choice(
    parameters: Vec<TrustedGenericParameter>,
    variants: Vec<TrustedEnumVariant>,
) -> TrustedCatalog {
    let base = TrustedCatalog::first_slice().unwrap();
    let names = ExternalNameEnvironment::partial_standard_library(
        base.names.modules().cloned(),
        base.names.declarations().cloned().chain([declaration(
            external_id(CHOICE),
            module(["std", "test"]),
            "Choice",
            false,
            DeclarationKind::Enum,
        )
        .unwrap()]),
        base.names
            .prelude_bindings()
            .flat_map(|(_, _, ids)| ids.iter().cloned()),
    )
    .unwrap();
    let signatures = TrustedSignatureEnvironment::with_inherent_owners(
        base.signatures
            .declarations()
            .cloned()
            .chain([TrustedDeclarationSignature::new(
                external_id(CHOICE),
                TrustedSignatureKind::Enum {
                    generic_parameters: parameters.into_boxed_slice(),
                    variants: variants.into_boxed_slice(),
                },
            )]),
        base.signatures.inherent_owners().cloned(),
    )
    .unwrap();
    TrustedCatalog::new_with_language_items(
        names,
        signatures,
        base.inhabitance,
        base.effects,
        base.language_items,
        base.runtime_hooks,
    )
    .unwrap()
}

fn variant(label: &str, payload: TrustedEnumPayload) -> TrustedEnumVariant {
    TrustedEnumVariant {
        id: external_id(&format!("{CHOICE}::{label}")),
        name: name(label, false),
        payload,
    }
}

fn check(catalog: &TrustedCatalog, functions: &str, expected: CompileDisposition) {
    let source = format!(
        "import std::test::Choice\nstruct Inner[T] {{ field v: T }}\nstruct Outer[T] {{ field v: Inner[T] }}\n{functions}\nfn main!() -> Unit = ()"
    );
    let request = FileSetRequest::single("main.eglur", source.into_bytes()).unwrap();
    let mut session = CompilerSession::build(request, SessionOptions::default()).unwrap();
    session
        .resolve_for(
            ProgramMode::Executable,
            &SupportProfile::semantic_core_v1(),
            Some(catalog),
        )
        .unwrap();
    let result = CompileAttempt::finalize(session.seal(None).unwrap(), None).unwrap();
    assert_eq!(
        result.disposition(),
        expected,
        "{functions}\n{}",
        result.render_human()
    );
    if let CompileAttempt::Unsupported(attempt) = result {
        let missing = attempt
            .trace()
            .trace()
            .missing()
            .map(|entry| entry.capability());
        assert!(
            missing.eq([CompileCapability::Typecheck(
                TypecheckCapability::AnalyzePatternCoverage
            )]),
            "{functions}"
        );
        assert!(
            attempt.diagnostics().diagnostics().is_empty(),
            "{functions}"
        );
    }
}

#[test]
fn catalog_enum_storage_uses_the_sum_of_variant_products() {
    let dead = variant(
        "Dead",
        TrustedEnumPayload::Named(Box::new([TrustedEnumField {
            id: external_id("std::test::Choice::Dead::n"),
            name: name("n", false),
            ty: TrustedTypeExpr::Never,
        }])),
    );
    for (variants, arms) in [
        (vec![], "None => 0"),
        (vec![dead.clone()], "None => 0"),
        (
            vec![variant(
                "Pair",
                TrustedEnumPayload::Tuple(Box::new([
                    TrustedTypeExpr::Primitive(PrimitiveType::Bool),
                    TrustedTypeExpr::Never,
                ])),
            )],
            "None => 0",
        ),
        (
            vec![dead, variant("Live", TrustedEnumPayload::Absent)],
            "None => 0, Some(_) => 1",
        ),
    ] {
        let catalog = choice(vec![], variants);
        let direct = format!("fn direct(x: Opt[Choice]) -> i64 = match x {{ {arms} }}");
        let nested = format!("fn nested(x: Opt[Outer[Choice]]) -> i64 = match x {{ {arms} }}");
        for functions in [
            nested.clone(),
            format!("{direct}\n{nested}"),
            format!("{nested}\n{direct}"),
        ] {
            check(&catalog, &functions, CompileDisposition::Succeeded);
        }
    }
}

#[test]
fn catalog_enum_storage_does_not_open_recursive_or_generic_actuals() {
    let recursive = intrinsic(IntrinsicNominal::Box, [nominal(external_id(CHOICE), [])]);
    for (catalog, ty) in [
        (
            choice(
                vec![],
                vec![variant(
                    "Next",
                    TrustedEnumPayload::Tuple(Box::new([recursive])),
                )],
            ),
            "Choice",
        ),
        (
            choice(
                vec![generic("T", [])],
                vec![variant(
                    "Wrap",
                    TrustedEnumPayload::Tuple(Box::new([TrustedTypeExpr::GenericParameter(0)])),
                )],
            ),
            "Choice[Never]",
        ),
    ] {
        let direct = format!("fn direct(x: Opt[{ty}]) -> i64 = match x {{ None => 0 }}");
        let nested = format!("fn nested(x: Opt[Outer[{ty}]]) -> i64 = match x {{ None => 0 }}");
        check(&catalog, &direct, CompileDisposition::Succeeded);
        for functions in [
            nested.clone(),
            format!("{direct}\n{nested}"),
            format!("{nested}\n{direct}"),
        ] {
            check(&catalog, &functions, CompileDisposition::Unsupported);
        }
    }
}
