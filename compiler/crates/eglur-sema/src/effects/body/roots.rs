use std::cell::RefCell;
use std::collections::BTreeSet;
use std::rc::{Rc, Weak};

use super::{LocalBindingId, PathScope};

// Ordered by scope so the last root determines the scope before escape.
#[derive(Clone, Copy, Eq, Ord, PartialEq, PartialOrd)]
pub(super) enum MutableRoot {
    Local(LocalBindingId),
    Boundary(LocalBindingId),
    Unknown,
}

#[derive(Clone, Default)]
pub(super) struct Roots(Rc<Candidates>);

#[derive(Clone, Default)]
struct Candidates {
    entries: BTreeSet<MutableRoot>,
    scope: RefCell<Option<CachedScope>>,
    #[cfg(test)]
    classifications: std::cell::Cell<usize>,
}

#[derive(Clone)]
struct CachedScope {
    escaped: Weak<BTreeSet<LocalBindingId>>,
    scope: PathScope,
}

impl Roots {
    pub(super) fn single(root: MutableRoot) -> Self {
        let mut roots = Self::default();
        roots.insert(root);
        roots
    }

    pub(super) fn or_unknown(self) -> Self {
        if self.is_empty() {
            Self::single(MutableRoot::Unknown)
        } else {
            self
        }
    }

    pub(super) fn is_empty(&self) -> bool {
        self.0.entries.is_empty()
    }

    pub(super) fn iter(&self) -> impl Iterator<Item = MutableRoot> + '_ {
        self.0.entries.iter().copied()
    }

    pub(super) fn insert(&mut self, root: MutableRoot) -> bool {
        if self.0.entries.contains(&root) {
            return false;
        }
        let candidates = Rc::make_mut(&mut self.0);
        *candidates.scope.get_mut() = None;
        candidates.entries.insert(root)
    }

    pub(super) fn extend(&mut self, other: &Self) {
        if self.is_empty() {
            *self = other.clone();
        } else {
            self.extend_recording(other, |_| {});
        }
    }

    pub(super) fn extend_recording(&mut self, other: &Self, mut added: impl FnMut(MutableRoot)) {
        if Rc::ptr_eq(&self.0, &other.0) {
            return;
        }
        for root in other.iter() {
            if self.insert(root) {
                added(root);
            }
        }
    }

    pub(super) fn remove_additions(&mut self, added: &Self) {
        let candidates = Rc::make_mut(&mut self.0);
        *candidates.scope.get_mut() = None;
        for root in added.iter() {
            let removed = candidates.entries.remove(&root);
            debug_assert!(removed);
        }
    }

    pub(super) fn scope_at_use(&self, escaped: &Rc<BTreeSet<LocalBindingId>>) -> PathScope {
        let version = Rc::downgrade(escaped);
        if let Some(cached) = self.0.scope.borrow().as_ref()
            && cached.escaped.ptr_eq(&version)
        {
            return cached.scope;
        }

        #[cfg(test)]
        self.0.classifications.update(|count| count + 1);
        let scope = match self.0.entries.last() {
            None => PathScope::Missing,
            Some(MutableRoot::Unknown) => PathScope::Nonlocal,
            Some(_) if self.intersects(escaped) => PathScope::Nonlocal,
            Some(MutableRoot::Boundary(_)) => PathScope::Boundary,
            Some(MutableRoot::Local(_)) => PathScope::Local,
        };
        self.0.scope.replace(Some(CachedScope {
            escaped: version,
            scope,
        }));
        scope
    }

    fn intersects(&self, escaped: &BTreeSet<LocalBindingId>) -> bool {
        if escaped.len() < self.0.entries.len() {
            escaped
                .iter()
                .any(|&binding| self.0.entries.contains(&MutableRoot::Local(binding)))
        } else {
            self.iter()
                .any(|root| matches!(root, MutableRoot::Local(id) if escaped.contains(&id)))
        }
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

    #[test]
    fn repeated_reads_and_arm_bindings_share_one_classification_per_escape_state() {
        let id = bindings();
        let mut state = FlowState::default();
        let mut roots = Roots::default();
        for i in 0..128 {
            roots.insert(MutableRoot::Local(id(i)));
        }
        state.rebind(id(128), roots.clone());

        state.begin_fork(128);
        for i in 0..128 {
            let mut captured = Roots::default();
            captured.extend(state.alias_roots(id(128)).unwrap());
            assert_eq!(state.scope_at_use(&captured), PathScope::Local);
            state.rebind(id(129 + i), captured);
            state.finish_arm();
        }
        state.finish_fork();
        assert_eq!(roots.0.classifications.get(), 1);

        state.mark_escaping(&Roots::single(MutableRoot::Local(id(127))));
        for i in 0..128 {
            let saved = state.alias_roots(id(129 + i)).unwrap();
            assert!(Rc::ptr_eq(&roots.0, &saved.0));
            assert_eq!(state.scope_at_use(saved), PathScope::Nonlocal);
        }
        assert_eq!(roots.0.classifications.get(), 2);
    }

    #[test]
    fn scope_distinguishes_absent_evidence_from_unknown_and_mixed_roots() {
        let id = bindings();
        let state = FlowState::default();
        let mut roots = Roots::default();
        assert_eq!(state.scope_at_use(&roots), PathScope::Missing);
        roots.insert(MutableRoot::Boundary(id(0)));
        roots.insert(MutableRoot::Local(id(1)));
        assert_eq!(state.scope_at_use(&roots), PathScope::Boundary);
        roots.insert(MutableRoot::Unknown);
        assert_eq!(state.scope_at_use(&roots), PathScope::Nonlocal);
        assert_eq!(
            PathScope::Nonlocal.join(PathScope::Missing),
            PathScope::Missing
        );
    }
}
