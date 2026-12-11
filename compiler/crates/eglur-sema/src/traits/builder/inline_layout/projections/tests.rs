use super::*;
use crate::{AssociatedProjection, ModuleId};

fn demand(head: usize) -> Demand {
    Demand {
        head,
        bindings: BTreeMap::new(),
    }
}

#[test]
fn projection_context_keeps_only_transitive_inputs_even_under_indirection() {
    let module = ModuleId::from_index(0).unwrap();
    let def = |index| DefId::from_index(module, index).unwrap();
    let parameter = |index| GenericParameterId::Source(def(index));
    let mut types = CanonicalTypeStore::new().unwrap();
    let [base, argument, forwarded, unused] =
        [0, 1, 2, 3].map(|i| types.generic_parameter(parameter(i)).unwrap());
    let boxed = types
        .nominal(NominalHead::Intrinsic(IntrinsicNominal::Box), [argument])
        .unwrap();
    let trait_args = types.intern_substitution([boxed]).unwrap();
    let projection = types
        .associated_projection(AssociatedProjection::new(
            base,
            TraitRef::new(CanonicalTarget::Source(def(4)), trait_args),
            CanonicalTarget::Source(def(5)),
        ))
        .unwrap();

    let mut layout = Layout::default();
    layout.definitions.push(Definition {
        target: CanonicalTarget::Source(def(6)),
        parameters: Box::new([parameter(0), parameter(1), parameter(2), parameter(3)]),
        edges: vec![Edge {
            site: 0,
            target: 0,
            arguments: types
                .intern_substitution([base, forwarded, argument, unused])
                .unwrap(),
        }],
        projections: vec![(1, projection)],
    });
    let inputs = layout.projection_inputs(&types).unwrap();
    assert_eq!(
        inputs,
        HashSet::from([parameter(0), parameter(1), parameter(2)])
    );
}

#[test]
fn shared_suffixes_expand_once_with_or_without_a_return_to_the_root() {
    const N: usize = 4096;
    let ranks = (1..=N).map(Some).collect::<Vec<_>>();
    for recursive in [false, true] {
        let mut active = vec![None; N];
        let mut cyclic = vec![false; 2 * N - 3 + usize::from(recursive)];
        let mut visits = vec![0; N];

        let complete = walk(demand(0), &ranks, &mut active, &mut cyclic, |node| {
            let i = node.head;
            visits[i] += 1;
            assert_eq!(visits[i], 1, "repeated suffix at {i}");
            let mut children = Vec::new();
            if i + 1 < N {
                children.push((2 * i, demand(i + 1)));
            } else if recursive {
                children.push((2 * N - 3, demand(0)));
            }
            if i + 2 < N {
                children.push((2 * i + 1, demand(i + 2)));
            }
            Ok(Some(children))
        })
        .unwrap();

        assert!(complete);
        assert!(visits.iter().all(|&n| n == 1));
        assert!(cyclic.iter().all(|&cycle| cycle == recursive));
    }
}

// States 1 and 3 are different applications of the same declaration. A path
// can close at either, but their outgoing edges need not agree.
const HEADS: [usize; 4] = [0, 1, 2, 1];

fn enumerate_paths(
    edges: &[Vec<usize>; 4],
    path: &mut Vec<usize>,
    state: usize,
    cyclic: &mut [bool; 16],
) {
    if let Some(start) = path.iter().position(|&n| HEADS[n] == HEADS[state]) {
        let mut previous = path[start];
        for &next in path[start + 1..].iter().chain([&state]) {
            cyclic[4 * previous + next] = true;
            previous = next;
        }
        return;
    }
    path.push(state);
    for &next in &edges[state] {
        enumerate_paths(edges, path, next, cyclic);
    }
    path.pop();
}

#[test]
fn cached_walk_agrees_with_all_paths_on_small_substitution_graphs() {
    let module = ModuleId::from_index(0).unwrap();
    let parameter = GenericParameterId::Source(DefId::from_index(module, 0).unwrap());
    let application = |state| {
        let mut node = demand(HEADS[state]);
        if state == 3 {
            node.bindings
                .insert(parameter.clone(), TypeId::from_index(0).unwrap());
        }
        node
    };

    for mask in 0..1_u16 << 12 {
        let mut bit = 1;
        let mut edges: [Vec<usize>; 4] = Default::default();
        for (from, children) in edges.iter_mut().enumerate() {
            for to in 0..4 {
                if from != to {
                    if mask & bit != 0 {
                        children.push(to);
                    }
                    bit <<= 1;
                }
            }
        }
        let mut expected = [false; 16];
        enumerate_paths(&edges, &mut Vec::new(), 0, &mut expected);

        for ranks in [[1, 2, 3], [1, 3, 2]] {
            let mut active = [None; 3];
            let mut actual = [false; 16];
            let complete = walk(
                application(0),
                &ranks.map(Some),
                &mut active,
                &mut actual,
                |node| {
                    let from = if node.bindings.is_empty() {
                        node.head
                    } else {
                        3
                    };
                    Ok(Some(
                        edges[from]
                            .iter()
                            .map(|&to| (4 * from + to, application(to)))
                            .collect(),
                    ))
                },
            )
            .unwrap();
            assert!(complete);
            assert_eq!(actual, expected, "{edges:?} ranks={ranks:?}");
            assert_eq!(active, [None; 3]);
        }
    }
}
