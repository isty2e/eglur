use super::session;
use eglur_driver::{CompileAttempt, ProgramMode, SupportProfile, TrustedCatalog};

pub(super) fn attempt(source: &str) -> CompileAttempt {
    let mut session = session(source);
    let catalog = TrustedCatalog::first_slice().unwrap();
    session
        .resolve_for(
            ProgramMode::Executable,
            &SupportProfile::semantic_core_v1(),
            Some(&catalog),
        )
        .unwrap();
    CompileAttempt::finalize(session.seal(None).unwrap(), None).unwrap()
}

pub(super) fn check(source: &str, expected: Option<(&str, &str)>) {
    let attempt = attempt(source);
    let Some((code, last_site)) = expected else {
        assert!(
            matches!(attempt, CompileAttempt::Succeeded(_)),
            "{source}\n{}",
            attempt.render_human()
        );
        return;
    };
    let CompileAttempt::Rejected(rejected) = attempt else {
        panic!(
            "expected rejection, got {:?}: {source}",
            attempt.disposition()
        );
    };
    let diagnostic = rejected.errors().first_error();
    assert_eq!(
        rejected
            .errors()
            .diagnostics()
            .iter()
            .filter(|d| d.severity() == eglur_diagnostics::Severity::Error)
            .count(),
        1,
        "{source}\n{:?}",
        rejected.errors()
    );
    assert_eq!(diagnostic.code().as_str(), code, "{source}");
    let span = diagnostic
        .primary_span()
        .as_source()
        .unwrap()
        .file_span()
        .range();
    let site = &source[span.start().as_usize()..span.end().as_usize()];
    assert_eq!(site.trim(), last_site, "{source}");
    assert_eq!(
        span.start().as_usize() + site.len() - site.trim_start().len(),
        source.rfind(last_site).unwrap(),
        "{source}"
    );
}

pub(super) fn pick(ty: &str, arms: &str) -> String {
    format!("fn pick(x: {ty}, flag: Bool) -> i64 = match x {{ {arms} }}\nfn main!() -> Unit = ()\n")
}
