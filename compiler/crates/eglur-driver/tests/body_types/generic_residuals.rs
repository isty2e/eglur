use std::fmt::Write;

use super::pattern_checks::{attempt, check, pick};
use eglur_driver::{CompileAttempt, CompileDisposition};

pub(super) const NESTED_FIELDS: &str =
    "struct Inner[T] { field value: T }\nstruct Outer[T] { field value: Inner[T] }";

#[test]
fn catalog_payload_in_nested_generic_fields_preserves_match_diagnostics() {
    let declarations = format!(
        "import std::io::TextError\n{NESTED_FIELDS}\nstruct Hold[T] {{ field error: TextError\nfield value: Inner[T] }}\nstruct Further[T] {{ field value: Hold[T] }}"
    );
    for (ty, arms, error) in [
        ("Opt[Hold[i64]]", "None => 0, Some(_) => 1", None),
        (
            "Opt[Further[i64]]",
            "None => 0",
            Some(("MATCH_NON_EXHAUSTIVE", "None")),
        ),
        ("Opt[Outer[TextError]]", "None => 0, Some(_) => 1", None),
        ("Res[Never, Outer[TextError]]", "Err(_) => 0", None),
        (
            "Res[i64, Hold[Never]]",
            "Ok(_) => 0, Err(_) => 1",
            Some(("MATCH_UNREACHABLE_ARM", "Err(_)")),
        ),
    ] {
        check(&format!("{declarations}\n{}", pick(ty, arms)), error);
    }
}

#[test]
fn catalog_refinement_preserves_nested_generic_match_proofs() {
    let declarations = concat!(
        "import std::io::TextError\n",
        "struct Leaf[A, B] { field left: Res[A, TextError]\nfield right: B }\n",
        "struct Branch[A, B] { field value: Res[A, Leaf[A, B]] }\n",
        "struct Tree[A, B] { field branch: Branch[A, B] }\n",
        "struct Stored[A, B] { field leaf: Leaf[A, B] }",
    );
    let arms = "None => 0, Some(_) => 1";
    let tree = "Opt[Tree[i64, i64]]";
    check(&format!("{declarations}\n{}", pick(tree, arms)), None);

    let from_source = format!("fn tree(x: {tree}) -> i64 = match x {{ {arms} }}");
    let missing = pick(tree, "None => 0");
    for prior in ["", from_source.as_str()] {
        check(
            &format!("{declarations}\n{prior}\n{missing}"),
            Some(("MATCH_NON_EXHAUSTIVE", "None")),
        );
    }

    let from_catalog =
        format!("fn stored(x: Opt[Stored[Never, i64]]) -> i64 = match x {{ {arms} }}");
    for (first, second) in [(&from_source, &from_catalog), (&from_catalog, &from_source)] {
        check(
            &format!("{declarations}\n{first}\n{second}\nfn main!() -> Unit = ()"),
            None,
        );
    }
}

#[test]
fn nested_generic_fields_preserve_and_exclude_residual_heads() {
    for (ty, arms, error) in [
        ("Opt[Outer[i64]]", "None => 0, Some(_) => 1", None),
        ("Opt[Outer[Never]]", "None => 0", None),
        (
            "Opt[Outer[i64]]",
            "None => 0",
            Some(("MATCH_NON_EXHAUSTIVE", "None")),
        ),
        (
            "Res[i64, Outer[Never]]",
            "Ok(_) => 1, Err(_) => 0",
            Some(("MATCH_UNREACHABLE_ARM", "Err(_)")),
        ),
        ("Res[Outer[Never], i64]", "Err(_) => 1", None),
    ] {
        check(&format!("{NESTED_FIELDS}\n{}", pick(ty, arms)), error);
    }
    check(
        &format!(
            "{NESTED_FIELDS}\nfn pick[T](x: Opt[Outer[T]]) -> i64 = match x {{ None => 0, Some(_) => 1 }}\nfn main!() -> Unit = ()"
        ),
        None,
    );
}

#[test]
fn a_nominal_actual_cannot_reuse_a_proof_from_outside_its_enclosing_head() {
    let declarations = concat!(
        "struct Cell[T] { field value: T }\n",
        "struct Relay { field value: Cell[Never] }\n",
        "struct Twice[T] { field value: Cell[Cell[T]] }",
    );
    let known = "fn empty(x: Opt[Relay]) -> i64 = match x { None => 0 }";
    let main = "fn main!() -> Unit = ()";
    check(&format!("{declarations}\n{known}\n{main}"), None);

    for ty in ["Cell[Cell[Never]]", "Cell[Relay]", "Twice[Never]"] {
        let nested = format!("fn nested(x: Opt[{ty}]) -> i64 = match x {{ None => 0 }}");
        for (first, second) in [(known, nested.as_str()), (nested.as_str(), known)] {
            let result = attempt(&format!("{declarations}\n{first}\n{second}\n{main}"));
            assert_eq!(
                result.disposition(),
                CompileDisposition::Unsupported,
                "{ty}: {}",
                result.render_human()
            );
        }
    }
}

#[test]
fn a_recursive_cut_survives_an_enclosing_generic_declaration() {
    let declarations = "enum A[T] { Next(Box[A[Never]], T) }\nstruct W[T] { field a: A[T] }";
    let known = "fn empty(x: Opt[A[Never]]) -> i64 = match x { None => 0 }";
    let wrapped = "fn nested(x: Opt[W[i64]]) -> i64 = match x { None => 0 }";
    for (first, second) in [(known, wrapped), (wrapped, known)] {
        let source = format!("{declarations}\n{first}\n{second}\nfn main!() -> Unit = ()");
        let result = attempt(&source);
        assert_eq!(
            result.disposition(),
            CompileDisposition::Unsupported,
            "{}",
            result.render_human()
        );
    }
}

#[test]
fn declaration_diamonds_can_grow_actuals_without_expanding_instances() {
    let mut declarations = String::from("struct L0[T] { field v: T }\n");
    for i in 1..=32 {
        let prev = i - 1;
        writeln!(
            declarations,
            "struct L{i}[T] {{ field a: L{prev}[(T, T)]\nfield b: L{prev}[Box[T]] }}"
        )
        .unwrap();
    }
    for (ty, arms) in [
        ("Opt[L32[Never]]", "None => 0"),
        ("Opt[L32[i64]]", "None => 0, Some(_) => 1"),
    ] {
        check(&format!("{declarations}{}", pick(ty, arms)), None);
    }
}

#[test]
fn nested_generic_variants_preserve_a_base_and_exclude_empty_sums() {
    let declarations = concat!(
        "enum Maybe[T] { Just(T)\nNothing }\n",
        "enum Wrap[T] { W(Maybe[T]) }\n",
        "enum One[T] { V(T) }\n",
        "enum Via[T] { V(One[T]) }",
    );
    for (ty, arms, error) in [
        ("Opt[Wrap[i64]]", "None => 0, Some(_) => 1", None),
        ("Res[Never, Wrap[Never]]", "Err(_) => 1", None),
        (
            "Opt[Wrap[Never]]",
            "None => 0",
            Some(("MATCH_NON_EXHAUSTIVE", "None")),
        ),
        ("Opt[Via[Never]]", "None => 0", None),
        ("Res[Via[i64], Never]", "Ok(_) => 0", None),
    ] {
        check(&format!("{declarations}\n{}", pick(ty, arms)), error);
    }
}

#[test]
fn generic_products_require_every_stored_parameter() {
    let declarations = concat!(
        "enum Both[A, B] { V(A, B) }\n",
        "enum Hold[T] { H(Both[T, i64]) }\n",
        "struct Stored[A, B] { field pair: Both[B, A] }\n",
        "struct Projected[A, B, C] { field pair: Both[C, A] }\n",
        "struct Repeated[A, B] { field pair: Both[B, B] }",
    );
    for (ty, arms, error) in [
        ("Opt[Hold[Never]]", "None => 0", None),
        ("Opt[Stored[i64, Never]]", "None => 0", None),
        ("Res[Stored[Never, i64], i64]", "Err(_) => 1", None),
        ("Opt[Repeated[i64, Never]]", "None => 0", None),
        (
            "Opt[Projected[i64, Never, i64]]",
            "None => 0",
            Some(("MATCH_NON_EXHAUSTIVE", "None")),
        ),
        (
            "Res[i64, Stored[i64, Never]]",
            "Ok(_) => 0, Err(_) => 1",
            Some(("MATCH_UNREACHABLE_ARM", "Err(_)")),
        ),
        (
            "Opt[Hold[i64]]",
            "None => 0",
            Some(("MATCH_NON_EXHAUSTIVE", "None")),
        ),
    ] {
        check(&format!("{declarations}\n{}", pick(ty, arms)), error);
    }
    check(
        &format!(
            "{declarations}\nfn f[T](x: Opt[Stored[i64, T]]) -> i64 = match x {{ None => 0 }}\nfn main!() -> Unit = ()"
        ),
        Some(("MATCH_NON_EXHAUSTIVE", "None")),
    );
}

#[test]
fn generic_sums_use_only_parameters_that_reach_a_variant() {
    let declarations = concat!(
        "struct Slot[T] { field value: T }\n",
        "enum Either[A, B] { Left(Slot[A])\nRight(Slot[B]) }\n",
        "struct Choice[A, B, C] { field value: Either[C, A] }\n",
        "struct Twice[A, B] { field value: Either[B, B] }",
    );
    for (ty, arms, error) in [
        ("Res[i64, Choice[Never, i64, Never]]", "Ok(_) => 0", None),
        ("Opt[Twice[i64, Never]]", "None => 0", None),
        (
            "Res[Choice[Never, Never, i64], i64]",
            "Err(_) => 0",
            Some(("MATCH_NON_EXHAUSTIVE", "Err(_)")),
        ),
        (
            "Opt[Choice[i64, Never, Never]]",
            "None => 0",
            Some(("MATCH_NON_EXHAUSTIVE", "None")),
        ),
    ] {
        check(&format!("{declarations}\n{}", pick(ty, arms)), error);
    }
}

#[test]
fn mixed_operations_preserve_definite_fields_without_guessing_about_other_actuals() {
    let declarations = concat!(
        "struct Mixed[A, B, C] { field choice: Res[A, B]\nfield tail: C }\n",
        "struct Wrapped[A, B, C] { field value: Mixed[A, B, C] }",
    );
    let proven = "fn proven(x: Opt[Wrapped[i64, Never, Never]]) -> i64 = match x { None => 0 }";
    let main = "fn main!() -> Unit = ()";
    check(&format!("{declarations}\n{proven}\n{main}"), None);

    for (ty, inhabited) in [("Never", false), ("i64", true)] {
        let other = format!(
            "fn other(x: Res[i64, Wrapped[{ty}, Never, i64]]) -> i64 = match x {{ Ok(_) => 0 }}"
        );
        for (first, second) in [(proven, other.as_str()), (other.as_str(), proven)] {
            let source = format!("{declarations}\n{first}\n{second}\n{main}");
            match attempt(&source) {
                CompileAttempt::Unsupported(_) => {}
                CompileAttempt::Succeeded(_) if !inhabited => {}
                CompileAttempt::Rejected(result) if inhabited => {
                    assert_eq!(
                        result.errors().first_error().code().as_str(),
                        "MATCH_NON_EXHAUSTIVE"
                    );
                }
                other => panic!("{source}\n{}", other.render_human()),
            }
        }
    }
}

#[test]
fn a_shared_two_parameter_declaration_tracks_both_actuals_through_a_diamond() {
    let mut declarations = String::from("struct L0[A, B] { field a: A\nfield b: B }\n");
    for depth in 1..=32 {
        let prev = depth - 1;
        writeln!(
            declarations,
            "struct L{depth}[A, B] {{ field left: L{prev}[(A, A), B]\nfield right: L{prev}[Box[A], B] }}"
        )
        .unwrap();
    }
    for (ty, error) in [
        ("Opt[L32[i64, Never]]", None),
        ("Opt[L32[Never, i64]]", None),
        ("Opt[L32[i64, i64]]", Some(("MATCH_NON_EXHAUSTIVE", "None"))),
    ] {
        check(&format!("{declarations}{}", pick(ty, "None => 0")), error);
    }
}
