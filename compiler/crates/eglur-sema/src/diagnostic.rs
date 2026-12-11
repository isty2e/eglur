use std::collections::BTreeMap;

use eglur_diagnostics::{
    Diagnostic, DiagnosticCode, DiagnosticDataValue, DiagnosticFailure, DiagnosticPhase,
    DiagnosticRoot, DiagnosticRootError, DiagnosticStore, DiagnosticStoreError, Poison,
    PrimarySpan, RelatedOrder, RelatedSpan, Severity, SourceObligationKey, SourceSpan,
};

#[cfg(test)]
mod source_obligation_tests;

pub(crate) fn record_name_not_found(
    store: &mut DiagnosticStore,
    span: SourceSpan,
    name: &str,
) -> Result<Poison, SemanticDiagnosticError> {
    let mut data = BTreeMap::new();
    data.insert("name".into(), DiagnosticDataValue::from(name));
    record_root(
        store,
        Diagnostic::new(
            code("NAME_NOT_FOUND"),
            Severity::Error,
            resolve_phase(),
            format!("name `{name}` not found"),
            PrimarySpan::Source(span),
        )
        .with_data(data),
    )
}

pub(crate) fn record_name_ambiguous(
    store: &mut DiagnosticStore,
    span: SourceSpan,
    name: &str,
    candidates: impl IntoIterator<Item = String>,
) -> Result<Poison, SemanticDiagnosticError> {
    let candidates = candidates.into_iter().collect::<Vec<_>>().join(", ");
    let mut data = BTreeMap::new();
    data.insert("name".into(), DiagnosticDataValue::from(name));
    data.insert("candidates".into(), DiagnosticDataValue::from(candidates));
    record_root(
        store,
        Diagnostic::new(
            code("NAME_AMBIGUOUS"),
            Severity::Error,
            resolve_phase(),
            format!("ambiguous name `{name}`"),
            PrimarySpan::Source(span),
        )
        .with_data(data),
    )
}

pub(crate) fn record_local_redeclaration(
    store: &mut DiagnosticStore,
    span: SourceSpan,
    first: SourceSpan,
    name: &str,
) -> Result<Poison, SemanticDiagnosticError> {
    let mut data = BTreeMap::new();
    data.insert("name".into(), DiagnosticDataValue::from(name));
    let related = RelatedSpan::new(first, "first binding declared here")
        .expect("static related-span label is non-empty");
    record_root(
        store,
        Diagnostic::new(
            code("LOCAL_BINDING_REDECLARATION"),
            Severity::Error,
            resolve_phase(),
            format!("local binding `{name}` redeclared"),
            PrimarySpan::Source(span),
        )
        .with_related([related], RelatedOrder::CodeDefined)
        .with_data(data),
    )
}

pub(crate) fn record_import_error(
    store: &mut DiagnosticStore,
    code_spelling: &'static str,
    message: impl Into<String>,
    span: SourceSpan,
) -> Result<Poison, SemanticDiagnosticError> {
    record_root(
        store,
        Diagnostic::new(
            code(code_spelling),
            Severity::Error,
            resolve_phase(),
            message.into(),
            PrimarySpan::Source(span),
        ),
    )
}

pub(crate) fn record_visibility_violation(
    store: &mut DiagnosticStore,
    span: SourceSpan,
) -> Result<Poison, SemanticDiagnosticError> {
    record_import_error(
        store,
        "VISIBILITY_VIOLATION",
        "visibility violation: declaration is private",
        span,
    )
}

pub(crate) fn record_public_contract_visibility_violation(
    store: &mut DiagnosticStore,
    span: SourceSpan,
) -> Result<Poison, SemanticDiagnosticError> {
    record_import_error(
        store,
        "VISIBILITY_VIOLATION",
        "visibility violation: public type contract exposes a private declaration",
        span,
    )
}

pub(crate) const fn impl_argument_diagnostic(
    violation: crate::ImplArgumentViolation,
) -> (&'static str, &'static str) {
    match violation {
        crate::ImplArgumentViolation::Ownership(_) => (
            "OWNERSHIP_TYPE_POSITION_FORBIDDEN",
            "Own type position is forbidden for an inferred impl argument",
        ),
        crate::ImplArgumentViolation::Reference(_) => (
            "REFERENCE_TYPE_POSITION_FORBIDDEN",
            "reference type position is forbidden for an inferred impl argument",
        ),
    }
}

pub(crate) fn record_shadowed_arm(
    store: &mut DiagnosticStore,
    later: SourceSpan,
    earlier: SourceSpan,
) -> Result<(), DiagnosticStoreError> {
    let witness = RelatedSpan::new(earlier, "this earlier pattern covers the later arm")
        .expect("static related-span label is non-empty");
    store.record_observation(
        Diagnostic::new(
            code("MATCH_SHADOWED_ARM"),
            Severity::Warning,
            type_phase(),
            "an earlier pattern covers this match arm",
            PrimarySpan::Source(later),
        )
        .with_related([witness], RelatedOrder::CodeDefined),
    )
}

pub(crate) fn record_type_error(
    store: &mut DiagnosticStore,
    code_spelling: &'static str,
    message: impl Into<String>,
    span: SourceSpan,
    data: BTreeMap<Box<str>, DiagnosticDataValue>,
) -> Result<Poison, SemanticDiagnosticError> {
    record_root(
        store,
        type_error_diagnostic(code_spelling, message, span, data),
    )
}

pub(crate) fn record_type_error_for_obligation(
    store: &mut DiagnosticStore,
    key: SourceObligationKey,
    code_spelling: &'static str,
    message: impl Into<String>,
    span: SourceSpan,
    data: BTreeMap<Box<str>, DiagnosticDataValue>,
) -> Result<Poison, SemanticDiagnosticError> {
    let diagnostic = type_error_diagnostic(code_spelling, message, span, data);
    record_root_for_obligation(store, key, diagnostic)
}

fn type_error_diagnostic(
    code_spelling: &'static str,
    message: impl Into<String>,
    span: SourceSpan,
    data: BTreeMap<Box<str>, DiagnosticDataValue>,
) -> Diagnostic {
    Diagnostic::new(
        code(code_spelling),
        Severity::Error,
        type_phase(),
        message.into(),
        PrimarySpan::Source(span),
    )
    .with_data(data)
}

pub(crate) fn source_obligation_key(target: &crate::CanonicalTarget) -> SourceObligationKey {
    let key = match target {
        crate::CanonicalTarget::Primitive(primitive) => {
            format!("primitive:{}", primitive.spelling())
        }
        crate::CanonicalTarget::Intrinsic(intrinsic) => {
            format!("intrinsic:{}", intrinsic.spelling())
        }
        crate::CanonicalTarget::Source(id) => {
            format!("source:{}:{}", id.module().get(), id.local())
        }
        crate::CanonicalTarget::External(id) => format!("external:{}", id.as_str()),
    };
    SourceObligationKey::new(key).expect("tagged target identity is non-empty")
}

pub(crate) fn record_type_error_with_related(
    store: &mut DiagnosticStore,
    code_spelling: &'static str,
    message: impl Into<String>,
    span: SourceSpan,
    related: impl IntoIterator<Item = RelatedSpan>,
    data: BTreeMap<Box<str>, DiagnosticDataValue>,
) -> Result<Poison, SemanticDiagnosticError> {
    record_root(
        store,
        type_error_diagnostic(code_spelling, message, span, data)
            .with_related(related, RelatedOrder::CodeDefined),
    )
}

pub(crate) fn record_type_error_with_related_for_obligation(
    store: &mut DiagnosticStore,
    key: SourceObligationKey,
    code_spelling: &'static str,
    message: impl Into<String>,
    span: SourceSpan,
    related: impl IntoIterator<Item = RelatedSpan>,
    data: BTreeMap<Box<str>, DiagnosticDataValue>,
) -> Result<Poison, SemanticDiagnosticError> {
    let diagnostic = type_error_diagnostic(code_spelling, message, span, data)
        .with_related(related, RelatedOrder::CodeDefined);
    record_root_for_obligation(store, key, diagnostic)
}

pub(crate) fn record_match_guard_effect(
    store: &mut DiagnosticStore,
    span: SourceSpan,
    related: impl IntoIterator<Item = RelatedSpan>,
) -> Result<Poison, SemanticDiagnosticError> {
    record_root(
        store,
        Diagnostic::new(
            code("MATCH_GUARD_EFFECT"),
            Severity::Error,
            effect_phase(),
            "match guard cannot perform an effect",
            PrimarySpan::Source(span),
        )
        .with_related(related, RelatedOrder::CodeDefined),
    )
}

pub(crate) fn record_effect_violation(
    store: &mut DiagnosticStore,
    message: impl Into<String>,
    span: SourceSpan,
    help: impl Into<Box<str>>,
    related: impl IntoIterator<Item = RelatedSpan>,
    caller: &str,
    callee: &str,
) -> Result<Poison, SemanticDiagnosticError> {
    let data = BTreeMap::from([
        (
            Box::<str>::from("caller"),
            DiagnosticDataValue::from(caller),
        ),
        (
            Box::<str>::from("callee"),
            DiagnosticDataValue::from(callee),
        ),
    ]);
    record_root(
        store,
        Diagnostic::new(
            code("EFFECT_VIOLATION"),
            Severity::Error,
            effect_phase(),
            message.into(),
            PrimarySpan::Source(span),
        )
        .with_help(help)
        .with_related(related, RelatedOrder::CodeDefined)
        .with_data(data),
    )
}

fn record_root(
    store: &mut DiagnosticStore,
    diagnostic: Diagnostic,
) -> Result<Poison, SemanticDiagnosticError> {
    #[cfg(test)]
    let observed = observation::prepare(&diagnostic, None);
    let root = DiagnosticRoot::source(diagnostic)?;
    let poison = store.record_failure(DiagnosticFailure::Root(root))?;
    #[cfg(test)]
    observation::publish(observed);
    Ok(poison)
}

fn record_root_for_obligation(
    store: &mut DiagnosticStore,
    key: SourceObligationKey,
    diagnostic: Diagnostic,
) -> Result<Poison, SemanticDiagnosticError> {
    #[cfg(test)]
    let observed = observation::prepare(&diagnostic, Some(&key));
    let root = DiagnosticRoot::source_obligation(key, diagnostic)?;
    let poison = store.record_failure(DiagnosticFailure::Root(root))?;
    #[cfg(test)]
    observation::publish(observed);
    Ok(poison)
}

#[cfg(test)]
pub(crate) mod observation;

fn code(spelling: &'static str) -> DiagnosticCode {
    DiagnosticCode::new(spelling).expect("semantic diagnostic code is statically valid")
}

fn resolve_phase() -> DiagnosticPhase {
    DiagnosticPhase::new("resolve").expect("resolve is a baseline diagnostic phase")
}

fn type_phase() -> DiagnosticPhase {
    DiagnosticPhase::new("type").expect("type is a baseline diagnostic phase")
}

fn effect_phase() -> DiagnosticPhase {
    DiagnosticPhase::new("effect").expect("effect is a baseline diagnostic phase")
}

#[derive(Debug)]
pub(crate) enum SemanticDiagnosticError {
    Root(DiagnosticRootError),
    Store(DiagnosticStoreError),
}

impl From<DiagnosticRootError> for SemanticDiagnosticError {
    fn from(error: DiagnosticRootError) -> Self {
        Self::Root(error)
    }
}

impl From<DiagnosticStoreError> for SemanticDiagnosticError {
    fn from(error: DiagnosticStoreError) -> Self {
        Self::Store(error)
    }
}

#[cfg(test)]
mod impl_argument_tests {
    use super::impl_argument_diagnostic;
    use crate::{
        CanonicalTypeStore, ImplArgumentViolation, IntrinsicNominal, NominalHead, PrimitiveType,
        ReferenceMutability,
    };

    #[test]
    fn messages_preserve_the_type_position_diagnostic_contract() {
        let mut types = CanonicalTypeStore::new().unwrap();
        let integer = types.primitive(PrimitiveType::I64).unwrap();
        let owned = types
            .nominal(NominalHead::Intrinsic(IntrinsicNominal::Own), [integer])
            .unwrap();
        let borrowed = types
            .reference(ReferenceMutability::Shared, integer)
            .unwrap();
        for (violation, expected_code, marker) in [
            (
                ImplArgumentViolation::Ownership(owned),
                "OWNERSHIP_TYPE_POSITION_FORBIDDEN",
                "Own",
            ),
            (
                ImplArgumentViolation::Reference(borrowed),
                "REFERENCE_TYPE_POSITION_FORBIDDEN",
                "reference",
            ),
        ] {
            let (code, message) = impl_argument_diagnostic(violation);
            assert_eq!(code, expected_code);
            for fragment in [marker, "type position", "forbidden"] {
                assert!(message.contains(fragment), "{message} lacks {fragment}");
            }
        }
    }
}
