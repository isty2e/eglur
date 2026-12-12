use std::collections::{BTreeMap, BTreeSet, HashMap};

use super::routes::{Routes, Split};
use super::{LocalBindingId, PathScope};

#[derive(Clone, Copy, Eq, Ord, PartialEq, PartialOrd)]
pub(super) enum MutableRoot {
    Local(LocalBindingId),
    Boundary(LocalBindingId),
    Unknown,
}

/// An immutable snapshot in one callable's arena. Zero is the empty set.
#[derive(Clone, Copy, Debug, Default, Eq, Hash, PartialEq)]
pub(super) struct Roots(usize);

impl Roots {
    pub(super) fn is_empty(self) -> bool {
        self.0 == 0
    }
}

#[derive(Clone, Copy)]
enum Node {
    Root(MutableRoot),
    Union([Roots; 2]),
    Split(Split, [Roots; 2]),
}

struct Entry {
    node: Node,
    key: Option<Split>,
    scope: PathScope,
    // Only the most recent inputs are retained. An escape change, a different
    // arm or an enclosing fork can invalidate a previous classification.
    classified: Option<(Roots, Routes, PathScope)>,
    projected: Option<Roots>,
    #[cfg(test)]
    classifications: usize,
}

#[derive(Default)]
pub(super) struct RootMaps {
    entries: Vec<Entry>,
    leaves: BTreeMap<MutableRoot, Roots>,
    opened: HashMap<Roots, [Roots; 2]>,
    escaped: Option<(Roots, BTreeSet<LocalBindingId>)>,
}

impl RootMaps {
    fn entry(&self, value: Roots) -> &Entry {
        &self.entries[value.0 - 1]
    }

    fn push(&mut self, node: Node, scope: PathScope) -> Roots {
        let key = match node {
            Node::Root(_) => None,
            Node::Split(key, _) => Some(key),
            Node::Union([l, r]) => self.key(l).max(self.key(r)),
        };
        self.entries.push(Entry {
            node,
            key,
            scope,
            classified: None,
            projected: None,
            #[cfg(test)]
            classifications: 0,
        });
        Roots(self.entries.len())
    }

    pub(super) fn single(&mut self, root: MutableRoot) -> Roots {
        if let Some(&value) = self.leaves.get(&root) {
            return value;
        }
        let scope = match root {
            MutableRoot::Local(_) => PathScope::Local,
            MutableRoot::Boundary(_) => PathScope::Boundary,
            MutableRoot::Unknown => PathScope::Nonlocal,
        };
        let value = self.push(Node::Root(root), scope);
        self.leaves.insert(root, value);
        value
    }

    fn base(&self, x: Roots) -> PathScope {
        if x.is_empty() {
            PathScope::Missing
        } else {
            self.entry(x).scope
        }
    }

    fn key(&self, x: Roots) -> Option<Split> {
        if x.is_empty() {
            None
        } else {
            self.entry(x).key
        }
    }

    pub(super) fn varies_on(&self, value: Roots, layer: usize) -> bool {
        self.key(value).is_some_and(|key| key.layer == layer)
    }

    // Walk only unions above this decision. Histories may be arbitrarily
    // deep and a shared operand contributes just once.
    fn terms(&self, x: Roots, key: Split) -> Vec<Roots> {
        let mut terms = Vec::new();
        let mut seen = BTreeSet::new();
        let mut pending = vec![x];
        while let Some(value) = pending.pop() {
            if !seen.insert(value.0) {
                continue;
            }
            if self.key(value) == Some(key)
                && let Node::Union(pair) = self.entry(value).node
            {
                pending.extend(pair);
            } else {
                terms.push(value);
            }
        }
        terms
    }

    fn halves(&mut self, x: Roots, key: Split) -> [Roots; 2] {
        if self.key(x) != Some(key) {
            return [x, x];
        }
        if let Node::Split(_, pair) = self.entry(x).node {
            return pair;
        }
        if let Some(&pair) = self.opened.get(&x) {
            return pair;
        }
        let mut pair = [Roots::default(); 2];
        for term in self.terms(x, key) {
            let [l, r] = self.halves(term, key);
            pair = [self.union(pair[0], l), self.union(pair[1], r)];
        }
        self.opened.insert(x, pair);
        pair
    }

    fn branch(&mut self, key: Split, pair: [Roots; 2]) -> Roots {
        let [a, b] = pair;
        if a == b {
            return a;
        }
        self.push(Node::Split(key, pair), self.base(a).join(self.base(b)))
    }

    pub(super) fn union(&mut self, x: Roots, y: Roots) -> Roots {
        if x == y || y.is_empty() {
            return x;
        }
        if x.is_empty() {
            return y;
        }
        // Keep joins symbolic. Distributing a conditional addition over every
        // enclosing match would materialize all subsets of the added roots.
        if let Node::Union(pair) = self.entry(x).node
            && pair.contains(&y)
        {
            return x;
        }
        if let Node::Union(pair) = self.entry(y).node
            && pair.contains(&x)
        {
            return y;
        }
        self.push(Node::Union([x, y]), self.base(x).join(self.base(y)))
    }

    pub(super) fn assign(&mut self, test: &Routes, old: Roots, new: Roots) -> Roots {
        if old == new || matches!(test, Routes::None) {
            return old;
        }
        let Some(test_key) = test.key() else {
            return new;
        };
        let key = self
            .key(old)
            .max(self.key(new))
            .map_or(test_key, |k| k.max(test_key));
        let [a, b] = self.halves(old, key);
        let [c, d] = self.halves(new, key);
        let [l, r] = test.halves(key);
        let pair = [self.assign(l, a, c), self.assign(r, b, d)];
        if pair == [a, b] {
            return old;
        }
        if pair == [c, d] {
            return new;
        }
        self.branch(key, pair)
    }

    /// Remove exactly one match dimension. The memo belongs to a single
    /// selection, so the same value may be projected differently in another arm.
    pub(super) fn project(
        &mut self,
        x: Roots,
        layer: usize,
        mask: &Routes,
        memo: &mut HashMap<Roots, (Routes, Roots)>,
    ) -> Roots {
        if matches!(mask, Routes::None) {
            return Roots::default();
        }
        let Some(key) = self.key(x).filter(|k| k.layer == layer) else {
            return x;
        };
        if matches!(mask, Routes::All)
            && let Some(value) = self.entry(x).projected
        {
            return value;
        }
        if let Some((seen, value)) = memo.get(&x)
            && seen.same(mask)
        {
            return *value;
        }
        let result = if matches!(self.entry(x).node, Node::Union(_)) {
            let mut result = Roots::default();
            for term in self.terms(x, key) {
                let projected = self.project(term, layer, mask, memo);
                result = self.union(result, projected);
            }
            result
        } else {
            let split = mask.key().map_or(key, |k| k.max(key));
            let [a, b] = self.halves(x, split);
            let [l, r] = mask.halves(split);
            let left = self.project(a, layer, l, memo);
            let right = self.project(b, layer, r, memo);
            self.union(left, right)
        };
        if matches!(mask, Routes::All) {
            self.entries[x.0 - 1].projected = Some(result);
        } else {
            memo.insert(x, (mask.clone(), result));
        }
        result
    }

    fn escape_index(&mut self, escaped: Roots) {
        if self.escaped.as_ref().is_some_and(|(x, _)| *x == escaped) {
            return;
        }
        // Successive stores extend the current set. A fork rollback or a
        // different route can instead require rebuilding from another snapshot.
        let (mut ids, added) = match (self.escaped.take(), self.entry(escaped).node) {
            (Some((base, ids)), Node::Union([l, r])) if base == l => (ids, r),
            (Some((base, ids)), Node::Union([l, r])) if base == r => (ids, l),
            _ => (BTreeSet::new(), escaped),
        };
        let mut seen = BTreeSet::new();
        let mut pending = vec![added];
        while let Some(x) = pending.pop() {
            if !seen.insert(x.0) {
                continue;
            }
            match self.entry(x).node {
                Node::Root(MutableRoot::Local(binding)) => {
                    ids.insert(binding);
                }
                Node::Root(_) => {}
                Node::Union(children) => pending.extend(children),
                Node::Split(..) => unreachable!("escape lookup requires one route"),
            }
        }
        self.escaped = Some((escaped, ids));
    }

    fn flat_scope(&mut self, x: Roots, escaped: Roots) -> PathScope {
        if x.is_empty() {
            return PathScope::Missing;
        }
        if let Some((version, _, scope)) = &self.entry(x).classified
            && *version == escaped
        {
            return *scope;
        }
        if !escaped.is_empty() {
            self.escape_index(escaped);
        }
        // Union chains can be as deep as the number of statements, independent
        // of expression depth. Visit each shared subgraph once per escape state.
        let mut pending = vec![(x, false)];
        while let Some((id, expanded)) = pending.pop() {
            let entry = self.entry(id);
            if entry
                .classified
                .as_ref()
                .is_some_and(|(v, _, _)| *v == escaped)
            {
                continue;
            }
            let scope = match entry.node {
                _ if escaped.is_empty() => entry.scope,
                Node::Root(MutableRoot::Local(binding))
                    if self
                        .escaped
                        .as_ref()
                        .is_some_and(|(_, ids)| ids.contains(&binding)) =>
                {
                    PathScope::Nonlocal
                }
                Node::Root(_) => entry.scope,
                Node::Union([l, r]) if expanded => {
                    let read = |i| {
                        self.entry(i)
                            .classified
                            .as_ref()
                            .expect("child classified")
                            .2
                    };
                    read(l).join(read(r))
                }
                Node::Union([l, r]) => {
                    pending.extend([(id, true), (r, false), (l, false)]);
                    continue;
                }
                Node::Split(..) => unreachable!("scope lookup requires one route"),
            };
            self.cache(id, escaped, Routes::All, scope);
        }
        self.entry(x)
            .classified
            .as_ref()
            .expect("root classified")
            .2
    }

    fn cache(&mut self, x: Roots, escaped: Roots, mask: Routes, scope: PathScope) {
        let entry = &mut self.entries[x.0 - 1];
        entry.classified = Some((escaped, mask, scope));
        #[cfg(test)]
        {
            entry.classifications += 1;
        }
    }

    pub(super) fn scope(&mut self, x: Roots, escaped: Roots, active: &[Routes]) -> PathScope {
        if x.is_empty() {
            return PathScope::Missing;
        }
        let Some(key) = self.key(x).max(self.key(escaped)) else {
            return self.flat_scope(x, escaped);
        };
        self.visit(
            x,
            escaped,
            active,
            key.layer,
            &active[key.layer],
            &mut HashMap::new(),
        )
        .expect("nonempty active match region")
    }

    fn joined_at(&self, value: Roots, key: Split) -> bool {
        self.key(value) == Some(key) && matches!(self.entry(value).node, Node::Union(_))
    }

    fn visit(
        &mut self,
        x: Roots,
        e: Roots,
        active: &[Routes],
        layer: usize,
        mask: &Routes,
        nested: &mut HashMap<(Roots, Roots), (Routes, PathScope)>,
    ) -> Option<PathScope> {
        if matches!(mask, Routes::None) {
            return None;
        }
        if x.is_empty() {
            return Some(PathScope::Missing);
        }
        let Some(key) = self.key(x).max(self.key(e)) else {
            return Some(self.flat_scope(x, e));
        };
        let mask = if key.layer == layer {
            mask
        } else {
            &active[key.layer]
        };
        let layer = key.layer;
        // Only the outermost result is independent of enclosing selections.
        if layer == 0 {
            if let Some((version, seen, scope)) = &self.entry(x).classified
                && *version == e
                && seen.same(mask)
            {
                return Some(*scope);
            }
        } else if let Some((seen, scope)) = nested.get(&(x, e))
            && seen.same(mask)
        {
            return Some(*scope);
        }

        // A possible exposure needs one alias and one escape on the same
        // route. Distribute over unions, but pair the two sides of each split.
        let scope = if self.joined_at(x, key) {
            self.terms(x, key)
                .into_iter()
                .filter_map(|term| self.visit(term, e, active, layer, mask, nested))
                .reduce(PathScope::join)?
        } else if self.joined_at(e, key) {
            self.terms(e, key)
                .into_iter()
                .filter_map(|term| self.visit(x, term, active, layer, mask, nested))
                .reduce(PathScope::join)?
        } else {
            let split = mask.key().map_or(key, |k| k.max(key));
            let [a, b] = self.halves(x, split);
            let [c, d] = self.halves(e, split);
            let [l, r] = mask.halves(split);
            let left = self.visit(a, c, active, layer, l, nested);
            let right = self.visit(b, d, active, layer, r, nested);
            left.into_iter().chain(right).reduce(PathScope::join)?
        };
        if layer == 0 {
            self.cache(x, e, mask.clone(), scope);
        } else {
            nested.insert((x, e), (mask.clone(), scope));
        }
        Some(scope)
    }

    pub(super) fn expose_store(&mut self, target: Roots, value: Roots, escaped: Roots) -> Roots {
        let added = self.stored([target, escaped, value], &mut HashMap::new());
        self.union(escaped, added)
    }

    // Restrict only the new exposure. Existing escapes survive every store.
    fn stored(&mut self, inputs: [Roots; 3], memo: &mut HashMap<[Roots; 3], Roots>) -> Roots {
        let [target, escaped, value] = inputs;
        if value.is_empty() {
            return value;
        }
        let Some(key) = self.key(target).max(self.key(escaped)) else {
            return match self.flat_scope(target, escaped) {
                PathScope::Boundary | PathScope::Nonlocal => value,
                _ => Roots::default(),
            };
        };
        if let Some(&result) = memo.get(&inputs) {
            return result;
        }
        let key = self.key(value).map_or(key, |v| v.max(key));
        let result = if let Some(i) = inputs.iter().position(|&v| self.joined_at(v, key)) {
            let mut result = Roots::default();
            for term in self.terms(inputs[i], key) {
                let mut part = inputs;
                part[i] = term;
                let exposure = self.stored(part, memo);
                result = self.union(result, exposure);
            }
            result
        } else {
            let [[a, b], [c, d], [e, f]] = inputs.map(|v| self.halves(v, key));
            let left = self.stored([a, c, e], memo);
            let right = self.stored([b, d, f], memo);
            self.branch(key, [left, right])
        };
        memo.insert(inputs, result);
        result
    }
}

#[cfg(test)]
mod tests {
    use super::super::FlowState;
    use super::*;
    use crate::ModuleId;
    use eglur_source::{FileId, SourceFile};
    use eglur_syntax::{FrontendOutcome, parse};

    fn bindings() -> impl Fn(usize) -> LocalBindingId {
        let source = SourceFile::new(FileId::new(0), b"fn f() -> Unit = ()".to_vec());
        let FrontendOutcome::Parsed(parsed) = parse(&source) else {
            panic!("fixture must parse");
        };
        let (body, _) = eglur_hir::lower(&parsed).bodies().next().unwrap();
        let module = ModuleId::from_index(0).unwrap();
        move |index| LocalBindingId::from_index(module, body, index).unwrap()
    }

    fn side(layer: usize, start: usize) -> Routes {
        Routes::interval(
            layer,
            2,
            crate::body_types::MatchTest {
                start,
                end: start + 1,
                partial: false,
            },
        )
    }

    #[test]
    fn conditional_additions_share_the_enclosing_maps() {
        const DEPTH: usize = 12;
        let id = bindings();
        let mut maps = RootMaps::default();
        let mut roots = maps.single(MutableRoot::Local(id(0)));
        for layer in 0..DEPTH {
            let extra = maps.single(MutableRoot::Local(id(layer + 1)));
            let joined = maps.union(roots, extra);
            roots = maps.assign(&side(layer, 1), roots, joined);
        }
        // One root, one conditional addition and one decision per level,
        // even though all subsets of the additions are possible.
        assert!(maps.entries.len() <= 1 + 3 * DEPTH);
        let escape = maps.single(MutableRoot::Local(id(1)));
        let mut active = vec![Routes::All; DEPTH];
        assert_eq!(maps.scope(roots, escape, &active), PathScope::Nonlocal);
        active[0] = side(0, 0);
        assert_eq!(maps.scope(roots, escape, &active), PathScope::Local);
        for layer in (0..DEPTH).rev() {
            roots = maps.project(roots, layer, &active[layer], &mut HashMap::new());
        }
        assert_eq!(maps.scope(roots, escape, &[]), PathScope::Local);
        let last = maps.single(MutableRoot::Local(id(DEPTH)));
        assert_eq!(maps.scope(roots, last, &[]), PathScope::Nonlocal);
    }

    #[test]
    fn a_store_exposes_its_source_only_where_its_destination_is_nonlocal() {
        let id = bindings();
        let mut maps = RootMaps::default();
        let [a, b, c, source] = [0, 1, 2, 3].map(|i| maps.single(MutableRoot::Local(id(i))));
        let outer = maps.assign(&side(0, 0), a, b);
        let combined = maps.union(outer, c);
        let target = maps.assign(&side(1, 1), outer, combined);
        for escaped in [a, b, c] {
            let exposed = maps.expose_store(target, source, escaped);
            for i in 0..2 {
                for j in 0..2 {
                    let active = [side(0, i), side(1, j)];
                    let expected = if escaped == [b, a][i] || j == 1 && escaped == c {
                        PathScope::Nonlocal
                    } else {
                        PathScope::Local
                    };
                    assert_eq!(maps.scope(source, exposed, &active), expected);
                    assert_eq!(maps.scope(escaped, exposed, &active), PathScope::Nonlocal);
                }
            }
        }
    }

    #[test]
    fn repeated_reads_and_arm_bindings_share_one_classification_per_escape_state() {
        let id = bindings();
        let mut state = FlowState::default();
        let mut roots = Roots::default();
        for i in 0..128 {
            let local = state.maps.single(MutableRoot::Local(id(i)));
            roots = state.maps.union(roots, local);
        }
        state.rebind(id(128), roots);

        state.begin_fork();
        for i in 0..128 {
            state.checkpoint();
            let captured = state.alias_roots(id(128)).unwrap();
            assert_eq!(state.scope_at_use(captured), PathScope::Local);
            state.rebind(id(129 + i), captured);
            assert_eq!(state.alias_roots(id(129 + i)), Some(roots));
            state.finish_arm();
            assert_eq!(state.alias_roots(id(129 + i)), None);
        }
        state.finish_fork();
        assert_eq!(state.maps.entry(roots).classifications, 1);

        let escaped = state.maps.single(MutableRoot::Local(id(127)));
        state.mark_escaping(escaped);
        for _ in 0..128 {
            let saved = state.alias_roots(id(128)).unwrap();
            assert_eq!(state.scope_at_use(saved), PathScope::Nonlocal);
        }
        assert_eq!(state.maps.entry(roots).classifications, 2);
    }

    #[test]
    fn scope_distinguishes_absent_evidence_from_unknown_and_mixed_roots() {
        let id = bindings();
        let mut state = FlowState::default();
        assert_eq!(state.scope_at_use(Roots::default()), PathScope::Missing);
        let boundary = state.maps.single(MutableRoot::Boundary(id(0)));
        let local = state.maps.single(MutableRoot::Local(id(1)));
        let roots = state.maps.union(boundary, local);
        assert_eq!(state.scope_at_use(roots), PathScope::Boundary);
        let unknown = state.maps.single(MutableRoot::Unknown);
        let mixed = state.maps.union(roots, unknown);
        assert_eq!(state.scope_at_use(mixed), PathScope::Nonlocal);
        assert_eq!(
            PathScope::Nonlocal.join(PathScope::Missing),
            PathScope::Missing
        );
    }
}
