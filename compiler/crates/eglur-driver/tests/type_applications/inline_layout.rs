use super::*;

const RECURSIVE: &str = "TYPE_RECURSIVE_LAYOUT_REQUIRES_INDIRECTION";

#[test]
fn rejects_recursive_inline_storage_in_the_typecheck_suite() {
    let path = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../../tests/conformance/core/typecheck.yaml");
    let suite: serde_yaml::Value =
        serde_yaml::from_reader(std::fs::File::open(path).unwrap()).unwrap();
    for case in suite["tests"].as_sequence().unwrap() {
        if case["expect"]["compile_error"]["code"].as_str() != Some(RECURSIVE) {
            continue;
        }
        let source = case["code"].as_str().unwrap();
        let (codes, disposition) = compile(source);
        assert_eq!(
            codes.first().map(String::as_str),
            Some(RECURSIVE),
            "{source}"
        );
        assert_eq!(disposition, CompileDisposition::Rejected);
    }
}

#[test]
fn an_ordinary_struct_named_seq_is_not_a_runtime_handle() {
    let source = "struct Seq[T] { field item: T }\nstruct Node { field next: Seq[Node] }\n";
    assert_eq!(compile(source).0, [RECURSIVE]);
}

#[test]
fn only_stored_arguments_resume_at_the_callers_declaration() {
    let wrappers = concat!(
        "struct Wrap[T] { field value: T }\n",
        "enum Either[A, B] { Left(A)\n Right { value: B } }\n",
        "struct Forward[T] { field value: Wrap[Either[i64, T]] }\n",
        "struct Empty[T] {}\n",
        "struct Indirect[T] { field value: Box[T] }\n",
    );
    for field in [
        "Wrap[Wrap[i64]]",
        "Forward[Forward[i64]]",
        "Forward[Leaf]",
        "Empty[Node]",
        "Indirect[Node]",
        "Wrap[Box[Node]]",
        "Seq[Node]",
        "Fn(Node) -> Node",
    ] {
        let source = format!(
            "{wrappers}struct Leaf {{ field value: Forward[i64] }}\nstruct Node {{ field next: {field} }}\n"
        );
        assert_eq!(
            compile(&source),
            (vec![], CompileDisposition::Succeeded),
            "{source}"
        );
    }
    for field in [
        "Forward[Node]",
        "Wrap[Wrap[Node]]",
        "Either[Node, i64]",
        "Forward[Opt[Node]]",
    ] {
        let source = format!("{wrappers}struct Node {{ field next: {field} }}\n");
        assert_eq!(compile(&source).0, [RECURSIVE], "{source}");
    }
}

#[test]
fn a_projection_uses_the_binding_for_its_own_path() {
    let declarations = concat!(
        "trait Link { type Item }\n",
        "struct Slot[T: Link] { field value: T::Item }\n",
        "struct Route[L: Link, R: Link] { field left: Box[Slot[L]]\n field right: Slot[R] }\n",
        "struct Node {}\nstruct Leaf {}\n",
        "impl Link for Leaf { type Item = i64 }\n",
    );
    for (binding, recursive) in [
        ("Route[Node, Leaf]", false),
        ("Route[Leaf, Node]", true),
        ("Box[Route[Leaf, Node]]", false),
        ("Opt[Slot[Node]]", true),
    ] {
        let source = format!(
            "{declarations}impl Link for Node {{ type Item = {binding} }}\nfn inspect(x: Route[Node, Leaf]) -> i64 = 0\n"
        );
        let (codes, disposition) = compile(&source);
        if recursive {
            assert_eq!(codes, [RECURSIVE], "{source}");
        } else {
            assert_eq!(
                disposition,
                CompileDisposition::Succeeded,
                "{source}: {codes:?}"
            );
        }
    }
}

#[test]
fn forwarded_projection_keeps_its_declaring_trait_arguments() {
    let declarations = concat!(
        "trait Link[U] { type Item }\n",
        "struct Slot[T: Link[U], U, V] { field next: T::Item }\n",
        "struct Route[T: Link[U], U, V] { field a: Slot[T, U, Box[V]]\n",
        " field b: Slot[T, U, Opt[V]] }\n",
        "struct Node {}\n",
        "fn inspect(x: Route[Node, i64, Bool]) -> i64 = 0\n",
    );
    for (binding, recursive) in [("i64", false), ("Route[Node, i64, Bool]", true)] {
        let source = format!("{declarations}impl Link[i64] for Node {{ type Item = {binding} }}\n");
        let (codes, disposition) = compile(&source);
        if recursive {
            assert_eq!(codes, [RECURSIVE], "{source}");
        } else {
            assert_eq!(
                disposition,
                CompileDisposition::Succeeded,
                "{source}: {codes:?}"
            );
        }
    }
}

#[test]
fn reports_the_first_cyclic_storage_type_not_a_leading_dependency() {
    let source = concat!(
        "struct Lead { field next: Later }\n",
        "enum First { End\n Next(i64, Opt[Other]) }\n",
        "struct Later { field next: Later }\n",
        "struct Other { field back: First }\n",
    );
    let mut session = session(source);
    let catalog = TrustedCatalog::first_slice().unwrap();
    session
        .resolve(&SupportProfile::semantic_core_v1(), Some(&catalog))
        .unwrap();
    let DiagnosticSnapshot::Rejected(snapshot) = session.into_diagnostics(None) else {
        panic!("expected recursive layout");
    };
    let diagnostic = &snapshot.diagnostics()[0];
    assert_eq!(diagnostic.code().as_str(), RECURSIVE);
    let span = diagnostic
        .primary_span()
        .as_source()
        .unwrap()
        .file_span()
        .range();
    assert_eq!(
        source[span.start().as_usize()..span.end().as_usize()].trim(),
        "Opt[Other]"
    );
    assert!(diagnostic.message().contains("First"));
}

#[test]
fn storage_validation_precedes_layout() {
    for source in [
        "enum Node { Next(Own[Node]) }\n",
        "struct Node { field next: Node\n field bad: Own[Node] }\n",
        "enum Node { Next(Node)\n Bad { value: Own[Node] } }\n",
    ] {
        assert_eq!(
            compile(source).0,
            ["OWNERSHIP_TYPE_POSITION_FORBIDDEN"],
            "{source}"
        );
    }
    let source = "struct Node { field next: Node\n field bad: i32[i64] }\n";
    assert_eq!(compile(source).0, ["TYPE_ARG_ARITY_MISMATCH"]);
    let independent = "struct Loop { field next: Loop }\nstruct Other { field bad: Own[i64] }\n";
    assert_eq!(
        compile(independent).0,
        [RECURSIVE, "OWNERSHIP_TYPE_POSITION_FORBIDDEN"]
    );
}
