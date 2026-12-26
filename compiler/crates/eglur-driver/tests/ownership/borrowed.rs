use super::{diagnostic_codes, session};
use eglur_driver::{ProgramMode, SupportProfile, TrustedCatalog};
use eglur_sema::{FactState, OwnershipBodyStatus, PhaseProduct};

const BORROW: &str = "OWNERSHIP_TRANSFER_FROM_BORROW";

fn check(source: &str, expected: &[&str], roots: &[&str]) {
    let mut session = session(source);
    let catalog = TrustedCatalog::first_slice().unwrap();
    let analysis = session
        .resolve_for(
            ProgramMode::Library,
            &SupportProfile::semantic_core_v1(),
            Some(&catalog),
        )
        .unwrap();
    assert!(
        !analysis.trace().has_unsupported(),
        "{source}\n{:?}",
        analysis.trace().unsupported().collect::<Vec<_>>()
    );
    let resolution = analysis.resolution().unwrap();
    let PhaseProduct::Performed(facts) = resolution.ownership_facts() else {
        panic!("{source}")
    };
    let function = resolution
        .declarations()
        .modules()
        .flat_map(eglur_sema::ModuleDeclarations::declarations)
        .find(|d| {
            d.name()
                .is_some_and(|n| n.spelling() == "f" || n.spelling() == "f!")
        })
        .unwrap();
    let FactState::Known(summary) = facts.body(function.id()) else {
        panic!("{source}\n{:?}", session.into_diagnostics(None))
    };
    assert_eq!(summary.status(), OwnershipBodyStatus::Checked, "{source}");
    let mut established = summary
        .roots()
        .iter()
        .map(|root| {
            resolution
                .names()
                .locals()
                .iter()
                .find(|local| local.id() == root.binding())
                .unwrap()
                .name()
                .spelling()
        })
        .collect::<Vec<_>>();
    established.sort();
    let sealed = session.seal(None).unwrap();
    assert_eq!(
        diagnostic_codes(sealed.diagnostics()),
        expected,
        "{source}\n{:?}",
        sealed.diagnostics()
    );
    assert_eq!(
        sealed.checked_program().is_some(),
        expected.is_empty(),
        "{source}"
    );
    assert_eq!(established, roots, "{source}");
    if expected == [BORROW] {
        let diagnostic = &sealed.diagnostics().diagnostics()[0];
        let span = diagnostic
            .primary_span()
            .as_source()
            .unwrap()
            .file_span()
            .range();
        assert_eq!(
            source[span.start().as_usize()..span.end().as_usize()].trim(),
            "*r",
            "{source}"
        );
        assert_eq!(
            diagnostic.message(),
            "cannot transfer ownership from a borrowed place"
        );
    }
}

#[test]
fn a_borrow_is_not_a_second_owner() {
    for source in [
        "fn f(r: &Own[i64]) -> Own[i64] = ((*r))",
        "fn f!(r: &mut Own[i64]) -> Own[i64] = *r",
        "fn f(r: &Own[i64]) -> Unit {\nlet y = *r\nlet z = *r\ndrop_own move y\ndrop_own move z\n}",
        "fn f(r: &Own[i64]) -> Own[i64] {\nlet y = *r\nlet z = move y\nreturn move z\n}",
        "fn f(r: &Own[i64]) -> Unit {\nlet y = *r\nlet p = &y\ndrop_own move y\nlet _ = p\n}",
        "fn pass(x: Own[i64]) -> Own[i64] = move x\nfn f(r: &Own[i64]) -> Own[i64] {\nlet y = pass(*r)\nreturn move y\n}",
        "fn f(r: &Own[i64]) -> Opt[Own[i64]] {\nlet y = Some(*r)\nreturn move y\n}",
        "fn f(r: &Own[i64]) -> Res[Own[i64], Str] {\nlet y: Res[Own[i64], Str] = Ok(*r)\nreturn move y\n}",
        "fn take(n: i64, x: Own[i64]) -> Unit { drop_own move x }\nfn f(r: &Own[i64]) -> Unit { take({ return }, *r) }",
    ] {
        check(source, &[BORROW], &[]);
    }
}

#[test]
fn a_place_can_be_borrowed_again() {
    for source in [
        "fn f(r: &i64) -> i64 = *r",
        "fn f(r: &Own[i64]) -> Unit {\nlet s = &((*r))\nlet _ = s\n}",
        "fn f!(r: &mut Own[i64]) -> Unit {\nlet s = &mut *r\nlet _ = s\n}",
        "fn inspect(r: &Own[i64]) -> Unit = ()\nfn f(r: &Own[i64]) -> Unit = inspect(r)",
    ] {
        check(source, &[], &[]);
    }
    check(
        "fn pass(n: i64, x: Own[i64]) -> Own[i64] = move x\nfn f(v: i64) -> Own[i64] {\nlet p = &v\nreturn pass(*p, own v)\n}",
        &[],
        &[],
    );
    check(
        "fn pass(n: &i64, x: Own[i64]) -> Own[i64] = move x\nfn f(v: i64) -> Own[i64] {\nlet p = &v\nreturn pass(p, own v)\n}",
        &["OWNERSHIP_USE_AFTER_DISCHARGE"],
        &[],
    );
    check(
        "fn pass(n: (i64, i64), x: Own[(i64, i64)]) -> Own[(i64, i64)] = move x\nfn f(v: (i64, i64)) -> Own[(i64, i64)] {\nlet p = &v\nreturn pass(*p, own v)\n}",
        &[],
        &[],
    );
    check("fn f(x: Own[i64]) -> Own[i64] = move x", &[], &["x"]);
    check(
        "fn f(x: Own[i64]) -> Own[i64] = x",
        &["OWNERSHIP_TRANSFER_REQUIRES_MOVE"],
        &["x"],
    );
}

#[test]
fn denied_reads_and_real_borrows_keep_different_diagnostics() {
    check(
        "fn f(x: Own[i64]) -> Own[i64] {\nlet r = &x\ndrop_own move x\nreturn *r\n}",
        &[BORROW],
        &["x"],
    );
    check(
        "fn f(x: Own[i64]) -> Unit {\nlet r = &x\ndrop_own move x\nlet p = &*r\nlet _ = p\n}",
        &["OWNERSHIP_USE_AFTER_DISCHARGE"],
        &["x"],
    );
    check(
        "fn f(r: &Own[i64], flag: Bool, x: Own[i64]) -> Unit {\nlet y = *r\nlet p = if flag { yield &y } else { yield &x }\ndrop_own move x\nlet _ = p\n}",
        &[BORROW],
        &["x"],
    );
    check(
        "fn f(v: i64) -> Own[i64] {\nlet p = &v\nlet x = own v\nlet a = *p\nreturn move x\n}",
        &["OWNERSHIP_USE_AFTER_DISCHARGE"],
        &["x"],
    );
    for statement in ["*r = move x", "let _ = *r"] {
        let source = format!("fn f!(r: &mut Own[i64], x: Own[i64]) -> Unit {{ {statement} }}");
        let mut session = session(&source);
        let catalog = TrustedCatalog::first_slice().unwrap();
        session
            .resolve_for(
                ProgramMode::Library,
                &SupportProfile::semantic_core_v1(),
                Some(&catalog),
            )
            .unwrap();
        assert_eq!(
            diagnostic_codes(&session.into_diagnostics(None)),
            ["OWNERSHIP_DISCARD_FORBIDDEN"],
            "{source}"
        );
    }
}

#[test]
fn impossible_question_edges_cannot_block_a_valid_result() {
    check(
        "fn f(x: Res[Own[i64], Never], v: i64) -> Res[Own[i64], Never] {\n\
           let r = &x\nlet a: Res[Own[i64], Never] = result {\n\
           let payload = (*r)?\ndrop_own move payload\nyield Ok(own v)\n}\n\
           drop_own move x\nreturn move a\n}",
        &[BORROW],
        &["a", "x"],
    );
    check(
        "fn f(stop: Opt[Never], n: i64) -> Opt[Own[i64]] {\n\
           let a: Opt[Own[i64]] = result {\nlet never = stop?\n\
           let skipped = own n\nyield Some(move skipped)\n}\nreturn move a\n}",
        &[],
        &["a"],
    );
}

#[test]
fn a_dead_borrowed_match_cannot_mark_the_enclosing_collector() {
    let inner = "match *r { p => { drop_own move p\nlet n = stop?\nyield n } }";
    let source = format!(
        "fn f(r: &Own[i64], stop: Opt[i64], n: i64) -> Opt[Own[i64]] {{\n\
             let out: Opt[Own[i64]] = result {{\nlet current = stop?\nreturn None\n\
             let skipped = {inner}\nyield Some(own n)\n}}\nreturn move out\n}}"
    );
    check(&source, &[BORROW], &["out"]);
}

#[test]
fn a_blocked_fault_crosses_a_result_but_not_an_inner_checked_block() {
    for (operation, roots) in [
        ("let failed = n + n", &[][..]),
        (
            "let caught: Res[i8, NumericError] = checked { yield n + n }",
            &["after"][..],
        ),
    ] {
        let source = format!(
            "fn f(r: &Own[i64], n: i8, v: i64) -> Unit {{\n\
          let outer: Res[i8, NumericError] = checked {{\nlet first = n + n\n\
          let inner: Opt[i8] = result {{\n\
          yield match *r {{ p => {{ drop_own move p\n{operation}\nreturn }} }}\n}}\nyield n\n}}\n\
          let after = own v\ndrop_own move after\n}}"
        );
        check(&source, &[BORROW], roots);
    }
}

#[test]
fn only_contributing_results_can_withhold_an_outer_binding() {
    for (transfer, roots) in [("return", &["y"][..]), ("yield", &[][..])] {
        for reverse in [true, false] {
            let bad = format!("{{ {transfer} *r }}");
            let good = "{ yield own n }";
            let (left, right) = if reverse {
                (good, bad.as_str())
            } else {
                (bad.as_str(), good)
            };
            check(
                &format!(
                    "fn f(r: &Own[i64], b: Bool, n: i64) -> Own[i64] {{\nlet y = if b {left} else {right}\nreturn move y\n}}"
                ),
                &[BORROW],
                roots,
            );
        }
    }
    check(
        "fn f(r: &Own[i64], x: Own[i64]) -> Own[i64] {\nlet y = {\nlet z = *r\ndrop_own move z\nyield move x\n}\nreturn move y\n}",
        &[BORROW],
        &["x", "y"],
    );
    for argument in [
        "tag(*r)",
        "match tag(*r) { true => true, false => false }",
        "{ let b = tag(*r)\nyield b }",
    ] {
        check(
            &format!(
                "fn tag(x: Own[i64]) -> Bool {{ drop_own move x\nreturn true }}\nfn make(b: Bool) -> Own[Bool] = own b\nfn f(r: &Own[i64]) -> Own[Bool] {{\nlet y = make({argument})\nreturn move y\n}}"
            ),
            &[BORROW],
            &["y"],
        );
    }
}

#[test]
fn borrowed_subjects_never_establish_payload_roots() {
    for source in [
        "fn f(r: &Own[i64]) -> Unit = match ((*r)) { y => { drop_own move y } }",
        "fn f(r: &Own[Never]) -> Unit = match *r {}",
        "fn f(r: &Own[i64], b: Bool) -> Unit {\nreturn\nmatch (if b { yield *r } else { yield *r }) { y => { drop_own move y } }\n}",
        "fn f(r: &Own[i64], b: Bool) -> Unit = match (if b { return } else { yield *r }) { y => { drop_own move y } }",
    ] {
        check(source, &[BORROW], &[]);
    }
    check(
        "fn f(x: Opt[Own[i64]]) -> Unit {\nlet r = &x\nmatch *r { Some(y) => { drop_own move y }, None => () }\ndrop_own move x\n}",
        &[BORROW],
        &["x"],
    );
}

#[test]
fn question_requires_both_the_payload_and_the_residual_handoff() {
    check(
        "fn f(x: Opt[Own[i64]], v: i64) -> Opt[Own[i64]] {\nlet r = &x\nlet a: Opt[Own[i64]] = result {\nlet inner = (*r)?\ndrop_own move inner\nyield Some(own v)\n}\ndrop_own move x\nreturn move a\n}",
        &[BORROW],
        &["x"],
    );
    check(
        "fn f(x: Opt[Own[i64]]) -> Opt[i64] = result {\nlet inner = (move x)?\ndrop_own move inner\nyield Some(1)\n}",
        &[],
        &["inner", "x"],
    );
}

#[test]
fn implicit_receiver_borrows_last_until_invocation() {
    let consumed = &["OWNERSHIP_USE_AFTER_DISCHARGE"][..];
    for (call, expected, roots) in [
        ("inspect(&c, own c)", consumed, &[][..]),
        ("c.take(own c)", consumed, &[][..]),
        ("{ let p = &c\nyield (*p).take(own c) }", consumed, &[][..]),
        ("{ let p = &c\nyield ({ yield *p }).take(own c) }", &[], &[]),
        ("((c.take))(own c)", consumed, &[][..]),
        (
            "((c.stop))({ let x = own c\nreturn move x })",
            &[],
            &["x"][..],
        ),
        ("(C { n: 1 }).take(own c)", &[], &[]),
    ] {
        let source = format!(
            "struct C {{\nfield n: i64\nfn take(self: &Self, other: Own[C]) -> Own[C] = move other\nfn stop(self: &Self, abort: Never) -> Own[C] = abort\n}}\n\
            fn inspect(c: &C, other: Own[C]) -> Own[C] = move other\n\
            fn f(c: C) -> Own[C] = {call}"
        );
        check(&source, expected, roots);
    }
}

#[test]
fn rejected_guard_blocks_only_its_matched_search_lanes() {
    let blocked = "match *r { p => { drop_own move p\nyield false } }";
    for (tail, established) in [
        (
            "Some(_) => { let later = own a\ndrop_own move later }, None => { let other = own b\ndrop_own move other }",
            &["other"][..],
        ),
        ("_ => { let shared = own b\ndrop_own move shared }", &[][..]),
        (
            "_ if flag => (), None => { let other = own b\ndrop_own move other }, Some(_) => ()",
            &[][..],
        ),
        (
            "None => { let other = own b\ndrop_own move other }, Some(_) => ()",
            &["other"][..],
        ),
    ] {
        check(
            &format!(
                "fn f(r: &Own[i64], input: Opt[i64], flag: Bool, a: i64, b: i64) -> Unit {{\n\
             match input {{ Some(_) if {blocked} => {{ let first = own a\ndrop_own move first }}, {tail} }}\n\
             let after = own flag\ndrop_own move after\n}}"
            ),
            &[BORROW],
            established,
        );
    }
    for nested in [true, false] {
        let inner = format!(
            "match move opt {{\n\
            Some(x) if {blocked} => {{ drop_own move x }},\n\
            Some(y) => {{ drop_own move y }},\n\
            None => {{ let other = own a\ndrop_own move other }} }}"
        );
        let body = if nested {
            format!("match flag {{ Some(_) if {{ {inner}\nyield false }} => (), _ => () }}")
        } else {
            inner
        };
        check(
            &format!(
                "fn f(r: &Own[i64], opt: Opt[Own[i64]], flag: Opt[i64], a: i64) -> Unit = {body}"
            ),
            &[BORROW],
            &["opt", "other"],
        );
    }
}

#[test]
fn a_blocked_body_does_not_block_guard_fallthrough() {
    check(
        "fn f(r: &Own[i64], flag: Bool, a: i64) -> Unit = match flag {\n\
        true if flag => match *r { p => { drop_own move p } },\n\
        true => { let later = own a\ndrop_own move later }, false => () }",
        &[BORROW],
        &["later"],
    );
}

#[test]
fn caught_question_edges_visit_only_their_own_result() {
    for (branch, expected) in [
        ("return None", &["out"][..]),
        ("let n = stop?\nreturn None", &[][..]),
        ("return None\nlet n = stop?", &["out"][..]),
        (
            "let nested: Opt[i64] = result { let n = stop?\nyield Some(n) }\nreturn None",
            &["out"][..],
        ),
        ("yield { return None }", &["out"][..]),
        ("yield Some(own v)", &[][..]),
    ] {
        let source = format!(
            "fn f(r: &Own[i64], stop: Opt[i64], flag: Bool, v: i64) -> Opt[Own[i64]] {{\n\
            let out: Opt[Own[i64]] = result {{\n\
              if flag {{ let n = stop? }}\n\
              yield match *r {{ p => {{ drop_own move p\n{branch} }} }}\n\
            }}\nreturn move out\n}}"
        );
        check(&source, &[BORROW], expected);
    }
}

#[test]
fn recovery_does_not_replace_independent_exit_obligations() {
    check(
        "fn f(x: Own[i64], r: &Own[i64]) -> Own[i64] { return *r }",
        &["OWNERSHIP_PATH_UNBALANCED"],
        &["x"],
    );
    check(
        "fn f(r: &Own[i64], x: Own[i64]) -> Own[i64] {\nlet y = *r\nlet p = &y\nlet z = move y\nlet _ = p\n{ let y = move x\nreturn move y }\n}",
        &[BORROW],
        &["x", "y"],
    );
    check(
        "fn f(r: &Own[i64], x: Own[i64]) -> Unit {\nreturn\ndrop_own move x\nlet y = *r\n}",
        &["OWNERSHIP_PATH_UNBALANCED"],
        &["x"],
    );
    check(
        "fn f(r: &Own[i64], x: Own[i64]) -> Unit {\ndrop_own move x\nreturn\nlet y = x\n}",
        &["OWNERSHIP_TRANSFER_REQUIRES_MOVE"],
        &["x"],
    );
}
