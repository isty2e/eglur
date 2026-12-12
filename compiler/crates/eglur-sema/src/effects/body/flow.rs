use super::roots::RootMaps;
use super::routes::Routes;
use super::{ExprId, LocalBindingId, MutableRoot, PathScope, Roots};
use std::collections::BTreeMap;

#[derive(Clone, Copy, Eq, Ord, PartialEq, PartialOrd)]
pub(super) enum Slot {
    Alias(LocalBindingId),
    Escapes,
}

#[derive(Default)]
pub(super) struct FlowState {
    pub(super) maps: RootMaps,
    pub(super) active: Vec<Routes>,
    values: BTreeMap<Slot, Roots>,
    undo: Vec<BTreeMap<Slot, Option<Roots>>>,
    forks: Vec<Fork>,
    results: BTreeMap<ExprId, Roots>,
}

#[derive(Default)]
struct Fork {
    arms: usize,
    changes: BTreeMap<Slot, (usize, Roots)>,
}

impl FlowState {
    pub(super) fn read(&self, slot: Slot) -> Option<Roots> {
        match slot {
            Slot::Escapes => Some(self.values.get(&slot).copied().unwrap_or_default()),
            Slot::Alias(_) => self.values.get(&slot).copied(),
        }
    }

    pub(super) fn escaped(&self) -> Roots {
        self.values.get(&Slot::Escapes).copied().unwrap_or_default()
    }

    pub(super) fn write(&mut self, slot: Slot, value: Roots) {
        let old = self.values.insert(slot, value);
        if let Some(changes) = self.undo.last_mut() {
            changes.entry(slot).or_insert(old);
        }
    }

    pub(super) fn alias_roots(&self, binding: LocalBindingId) -> Option<Roots> {
        self.read(Slot::Alias(binding))
    }

    pub(super) fn rebind(&mut self, binding: LocalBindingId, roots: Roots) {
        let value = if roots.is_empty() {
            self.maps.single(MutableRoot::Unknown)
        } else {
            roots
        };
        self.write(Slot::Alias(binding), value);
    }

    pub(super) fn record_result(&mut self, id: ExprId, value: Roots) {
        let existing = self.results.entry(id).or_default();
        *existing = self.maps.union(*existing, value);
    }

    pub(super) fn result(&self, id: ExprId) -> Option<Roots> {
        self.results.get(&id).copied()
    }

    pub(super) fn mark_escaping(&mut self, roots: Roots) {
        if !roots.is_empty() {
            let value = self.maps.union(self.escaped(), roots);
            if value != self.escaped() {
                self.write(Slot::Escapes, value);
            }
        }
    }

    pub(super) fn store(&mut self, target: Roots, value: Roots) {
        if value.is_empty() {
            return;
        }
        let escaped = self.maps.expose_store(target, value, self.escaped());
        if escaped != self.escaped() {
            self.write(Slot::Escapes, escaped);
        }
    }

    pub(super) fn scope_at_use(&mut self, roots: Roots) -> PathScope {
        self.maps.scope(roots, self.escaped(), &self.active)
    }

    pub(super) fn checkpoint(&mut self) {
        self.undo.push(BTreeMap::new());
    }

    /// Restore the entry and retain only changes visible outside this scope.
    pub(super) fn rollback(&mut self) -> BTreeMap<Slot, Roots> {
        let edits = self.undo.pop().expect("open flow checkpoint");
        let mut result = BTreeMap::new();
        for (slot, old) in edits {
            let exit = match old {
                Some(entry) => self.values.insert(slot, entry),
                None => self.values.remove(&slot),
            }
            .expect("written slot");
            if old.is_some() || slot == Slot::Escapes {
                result.insert(slot, exit);
            }
        }
        result
    }

    pub(super) fn begin_fork(&mut self) {
        self.forks.push(Fork::default());
    }

    pub(super) fn finish_arm(&mut self) {
        let edits = self.rollback();
        let fork = self.forks.last_mut().expect("open fork");
        fork.arms += 1;
        for (slot, exit) in edits {
            let (count, joined) = fork.changes.entry(slot).or_default();
            *count += 1;
            *joined = self.maps.union(*joined, exit);
        }
    }

    pub(super) fn finish_fork(&mut self) {
        let fork = self.forks.pop().expect("open fork");
        for (slot, (count, mut value)) in fork.changes {
            if count < fork.arms {
                value = self.maps.union(value, self.read(slot).expect("outer slot"));
            }
            self.write(slot, value);
        }
    }
}
