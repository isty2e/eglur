use super::*;
use crate::{
    CompileAttempt, CompileDisposition, CompilerSession, FileSetRequest, ProgramMode,
    SessionOptions, SupportProfile,
};
use eglur_sema::{
    CanonicalTarget, CompileCapability, DeclarationSignature, FactState, ResolutionKey,
    ResolvedName, SemanticFact, TrustedEnumField, TypecheckCapability,
};

const CHOICE: &str = "std::test::Choice";

fn choice(
    parameters: Vec<TrustedGenericParameter>,
    variants: Vec<TrustedEnumVariant>,
) -> TrustedCatalog {
    try_choice(parameters, variants).unwrap()
}

fn try_choice(
    parameters: Vec<TrustedGenericParameter>,
    variants: Vec<TrustedEnumVariant>,
) -> Result<TrustedCatalog, TrustedCatalogError> {
    let base = TrustedCatalog::first_slice().unwrap();
    let names = ExternalNameEnvironment::partial_standard_library(
        base.names().modules().cloned(),
        base.names().declarations().cloned().chain([declaration(
            external_id(CHOICE),
            module(["std", "test"]),
            "Choice",
            false,
            DeclarationKind::Enum,
        )
        .unwrap()]),
        base.names()
            .prelude_bindings()
            .flat_map(|(_, _, ids)| ids.iter().cloned()),
    )
    .unwrap();
    let signatures = TrustedSignatureEnvironment::with_inherent_owners(
        base.signatures()
            .declarations()
            .cloned()
            .chain([TrustedDeclarationSignature::new(
                external_id(CHOICE),
                TrustedSignatureKind::Enum {
                    generic_parameters: parameters.into_boxed_slice(),
                    variants: variants.into_boxed_slice(),
                },
            )]),
        base.signatures().inherent_owners().cloned(),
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
}

#[test]
fn tensor_source_ids_cannot_be_reused_by_variants_or_payload_fields() {
    let cases = [
        TrustedEnumVariant {
            id: external_id(TENSOR_ONES),
            ..variant("Seen", TrustedEnumPayload::Absent)
        },
        variant(
            "Record",
            TrustedEnumPayload::Named(Box::new([TrustedEnumField {
                id: external_id(TENSOR_ZEROS),
                name: name("value", false),
                ty: TrustedTypeExpr::Primitive(PrimitiveType::Bool),
            }])),
        ),
    ];
    for (member, conflict) in cases.into_iter().zip([TENSOR_ONES, TENSOR_ZEROS]) {
        assert!(matches!(
            try_choice(vec![], vec![member]),
            Err(TrustedCatalogError::UnexpectedGeneralSignature(id)) if id == external_id(conflict)
        ));
    }
}

#[test]
fn a_complete_empty_catalog_enum_has_no_constructors() {
    let catalog = choice(vec![], vec![]);
    let result = compile(&catalog, "fn read() -> Choice = Choice::Missing");
    let CompileAttempt::Rejected(rejected) = result else {
        panic!("expected a missing name, got {}", result.render_human());
    };
    assert_eq!(
        rejected.errors().first_error().code().as_str(),
        "NAME_NOT_FOUND"
    );
}

#[test]
fn variant_paths_share_opaque_ids_with_normalized_signatures() {
    let variants = [
        ("Empty", "member-z", TrustedEnumPayload::Absent),
        (
            "Pair",
            "member-a",
            TrustedEnumPayload::Tuple(Box::new([
                TrustedTypeExpr::Primitive(PrimitiveType::Bool),
                TrustedTypeExpr::Primitive(PrimitiveType::Bool),
            ])),
        ),
        (
            "Record",
            "member-c",
            TrustedEnumPayload::Named(Box::new([TrustedEnumField {
                id: external_id("field-id"),
                name: name("value", false),
                ty: TrustedTypeExpr::Primitive(PrimitiveType::Bool),
            }])),
        ),
    ];
    let catalog = choice(
        vec![],
        variants
            .iter()
            .map(|(label, id, payload)| TrustedEnumVariant {
                id: external_id(id),
                ..variant(label, payload.clone())
            })
            .collect(),
    );
    for ((label, id, _), (expression, pattern)) in variants.into_iter().zip([
        ("Empty", "Empty"),
        ("Pair(true, false)", "Pair(_, _)"),
        ("Record { value: true }", "Record { value: _ }"),
    ]) {
        let source = format!(
            "import std::test::Choice as Alias\n\
             fn make() -> Alias = Alias::{expression}\n\
             fn check(x: Alias) -> Bool = match x {{ std::test::Choice::{pattern} => true, _ => false }}"
        );
        let request = FileSetRequest::single("main.eglur", source.clone().into_bytes()).unwrap();
        let mut session = CompilerSession::build(request, SessionOptions::default()).unwrap();
        let analysis = session
            .resolve(&SupportProfile::semantic_core_v1(), Some(&catalog))
            .unwrap();
        let resolution = analysis.resolution().unwrap();
        let target = CanonicalTarget::External(external_id(id));
        let uses = resolution
            .names()
            .facts()
            .filter_map(|(key, fact)| match fact {
                SemanticFact::Known(ResolvedName::Declarations(targets))
                    if targets.as_ref() == std::slice::from_ref(&target) =>
                {
                    Some(key)
                }
                _ => None,
            })
            .collect::<Vec<_>>();
        assert!(
            uses.iter()
                .any(|key| matches!(key, ResolutionKey::Expression { .. })),
            "{source}"
        );
        assert!(
            uses.iter()
                .any(|key| matches!(key, ResolutionKey::Pattern { .. })),
            "{source}"
        );
        assert!(matches!(
            resolution.signatures().declaration(&target),
            FactState::Known(DeclarationSignature::EnumVariant { owner, name: member, .. })
                if *owner == CanonicalTarget::External(external_id(CHOICE)) && *member == name(label, false)
        ));
        let missing = analysis.trace().missing().collect::<Vec<_>>();
        let [refusal] = missing.as_slice() else {
            panic!("expected one unsupported capability for {source}: {missing:?}");
        };
        assert_eq!(
            refusal.capability(),
            CompileCapability::Typecheck(TypecheckCapability::CheckTrustedEnumVariants),
            "{source}"
        );
        assert_eq!(refusal.locations().len(), 2, "{source}");
        assert!(
            session.into_diagnostics(None).diagnostics().is_empty(),
            "{source}"
        );
    }
}

#[test]
fn variant_refusal_keeps_independent_diagnostics() {
    let catalog = choice(vec![], vec![variant("Known", TrustedEnumPayload::Absent)]);
    let result = compile(
        &catalog,
        "fn f() -> Choice = Choice::Known\nfn g() -> Choice = Choice::Typo",
    );
    let CompileAttempt::Unsupported(attempt) = result else {
        panic!(
            "expected an unsupported variant, got {}",
            result.render_human()
        );
    };
    assert!(
        attempt
            .diagnostics()
            .diagnostics()
            .iter()
            .map(|diagnostic| diagnostic.code().as_str())
            .eq(["NAME_NOT_FOUND"])
    );
    assert!(
        attempt
            .trace()
            .trace()
            .missing()
            .map(|entry| entry.capability())
            .eq([CompileCapability::Typecheck(
                TypecheckCapability::CheckTrustedEnumVariants
            )])
    );
}

fn variant(label: &str, payload: TrustedEnumPayload) -> TrustedEnumVariant {
    TrustedEnumVariant {
        id: external_id(&format!("{CHOICE}::{label}")),
        name: name(label, false),
        payload,
    }
}

fn compile(catalog: &TrustedCatalog, functions: &str) -> CompileAttempt {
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
    CompileAttempt::finalize(session.seal(None).unwrap(), None).unwrap()
}

fn check(catalog: &TrustedCatalog, functions: &str, expected: CompileDisposition) {
    let result = compile(catalog, functions);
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
        (
            vec![variant(
                "Error",
                TrustedEnumPayload::Tuple(Box::new([nominal(external_id(TEXT_ERROR), [])])),
            )],
            "None => 0, Some(_) => 1",
        ),
        (
            vec![variant(
                "Error",
                TrustedEnumPayload::Tuple(Box::new([
                    nominal(external_id(TEXT_ERROR), []),
                    TrustedTypeExpr::Never,
                ])),
            )],
            "None => 0",
        ),
    ] {
        let catalog = choice(vec![], variants);
        let direct = format!("fn direct(x: Opt[Choice]) -> i64 = match x {{ {arms} }}");
        let nested = format!("fn nested(x: Opt[Outer[Choice]]) -> i64 = match x {{ {arms} }}");
        for functions in [
            nested.clone(),
            format!("{direct}\n{nested}"),
            format!("{nested}\n{direct}"),
            format!(
                "struct Field[T] {{ field item: Choice\nfield t: T }}\nstruct Holder[T] {{ field inner: Field[T] }}\nfn stored(x: Opt[Holder[i64]]) -> i64 = match x {{ {arms} }}"
            ),
        ] {
            check(&catalog, &functions, CompileDisposition::Succeeded);
        }
    }
}

#[test]
fn nested_recursive_or_generic_catalog_enums_remain_unclassified() {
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

#[test]
fn recursive_catalog_fields_preserve_independent_source_facts() {
    let recursive = intrinsic(IntrinsicNominal::Box, [nominal(external_id(CHOICE), [])]);
    let catalog = choice(
        vec![],
        vec![variant(
            "Next",
            TrustedEnumPayload::Tuple(Box::new([recursive])),
        )],
    );
    let envelope = "struct Envelope[T] { field inner: Mask[T] }";
    for (fields, ty, arms) in [
        ("field token: T\nfield chain: Choice", "Never", "None => 0"),
        ("field chain: Choice\nfield token: T", "Never", "None => 0"),
        (
            "field either: Res[T, Choice]",
            "i64",
            "None => 0, Some(_) => 1",
        ),
        (
            "field either: Res[Choice, T]",
            "i64",
            "None => 0, Some(_) => 1",
        ),
    ] {
        let source = format!(
            "struct Mask[T] {{ {fields} }}\n{envelope}\nfn pick(x: Opt[Envelope[{ty}]]) -> i64 = match x {{ {arms} }}"
        );
        check(&catalog, &source, CompileDisposition::Succeeded);
    }
}

#[test]
fn catalog_refinement_preserves_a_nested_empty_product() {
    let catalog = choice(vec![], vec![]);
    let declarations = concat!(
        "struct Leaf[A, B] { field value: Res[(A, Choice), B] }\n",
        "struct Branch[A, B] { field left: A\nfield right: Leaf[A, B] }\n",
        "struct Tree[A, B] { field branch: Branch[A, B] }",
    );
    let source = |arms| {
        format!("{declarations}\nfn pick(x: Opt[Tree[Never, i64]]) -> i64 = match x {{ {arms} }}")
    };
    check(
        &catalog,
        &source("None => 0"),
        CompileDisposition::Succeeded,
    );
    let result = compile(&catalog, &source("None => 0, Some(_) => 1"));
    let CompileAttempt::Rejected(rejected) = result else {
        panic!("{}", result.render_human());
    };
    assert!(
        rejected
            .errors()
            .diagnostics()
            .iter()
            .map(|d| d.code().as_str())
            .eq(["MATCH_UNREACHABLE_ARM"])
    );
}

#[test]
fn the_same_type_in_a_catalog_cycle_and_in_source_has_order_independent_coverage() {
    let boxed = intrinsic(IntrinsicNominal::Box, [nominal(external_id(CHOICE), [])]);
    let either = intrinsic(
        IntrinsicNominal::Res,
        [TrustedTypeExpr::Primitive(PrimitiveType::I64), boxed],
    );
    let catalog = choice(
        vec![],
        vec![variant(
            "Next",
            TrustedEnumPayload::Tuple(Box::new([either])),
        )],
    );
    let known = "fn known(x: Opt[Outer[Res[i64, Box[Choice]]]]) -> i64 = match x { None => 0 }";
    let undecided =
        "fn undecided(x: Opt[Outer[Choice]]) -> i64 = match x { None => 0, Some(_) => 1 }";
    check(&catalog, known, CompileDisposition::Rejected);
    check(&catalog, undecided, CompileDisposition::Unsupported);
    for source in [
        format!("{known}\n{undecided}"),
        format!("{undecided}\n{known}"),
    ] {
        let result = compile(&catalog, &source);
        let CompileAttempt::Unsupported(attempt) = result else {
            panic!("{source}\n{}", result.render_human());
        };
        let diagnostics = attempt.diagnostics().diagnostics();
        assert!(
            diagnostics
                .iter()
                .map(|d| d.code().as_str())
                .eq(["MATCH_NON_EXHAUSTIVE"]),
            "{source}\n{diagnostics:?}"
        );
    }
}
