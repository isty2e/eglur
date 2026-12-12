use std::collections::{BTreeMap, BTreeSet, btree_map::Entry};
use std::rc::Rc;

use super::{LocalBindingId, MutableRoot, PathScope, Roots};

type Aliases = BTreeMap<LocalBindingId, Roots>;

#[derive(Default)]
pub(super) struct FlowState {
    aliases: Aliases,
    // This is the sole strong owner. make_mut invalidates weak scope keys
    // on both escape and rollback without copying the set.
    escaped: Rc<BTreeSet<LocalBindingId>>,
    forks: Vec<Fork>,
}

struct Fork {
    arm_count: usize,
    finished: usize,
    arm: ArmChanges,
    aliases_at_exit: BTreeMap<LocalBindingId, AliasContribution>,
    escaped_at_exit: BTreeSet<LocalBindingId>,
}

#[derive(Default)]
struct ArmChanges {
    aliases: BTreeMap<LocalBindingId, AliasUndo>,
    escaped: BTreeSet<LocalBindingId>,
}

enum AliasUndo {
    Replaced(Option<Roots>),
    Added(Roots),
}

struct AliasContribution {
    replacing_arms: usize,
    roots: Roots,
}

impl FlowState {
    pub(super) fn alias_roots(&self, binding: LocalBindingId) -> Option<&Roots> {
        self.aliases.get(&binding)
    }

    pub(super) fn rebind(&mut self, binding: LocalBindingId, roots: Roots) {
        let previous = self.aliases.insert(binding, roots);
        let Some(fork) = self.forks.last_mut() else {
            return;
        };

        match fork.arm.aliases.entry(binding) {
            Entry::Vacant(slot) => {
                slot.insert(AliasUndo::Replaced(previous));
            }
            Entry::Occupied(mut slot) => {
                // A nested join may already have extended the value we just displaced.
                if let AliasUndo::Added(roots) = slot.get() {
                    let mut entry = previous.expect("an extended alias has a live value");
                    entry.remove_additions(roots);
                    slot.insert(AliasUndo::Replaced(Some(entry)));
                }
            }
        }
    }

    fn extend_alias(&mut self, binding: LocalBindingId, roots: Roots) {
        if roots.is_empty() {
            return;
        }
        let Some(live) = self.aliases.get_mut(&binding) else {
            // Arm-local bindings have no earlier value to preserve.
            self.rebind(binding, roots);
            return;
        };

        live.extend_recording(&roots, |root| {
            let Some(fork) = self.forks.last_mut() else {
                return;
            };
            let undo = fork
                .arm
                .aliases
                .entry(binding)
                .or_insert_with(|| AliasUndo::Added(Roots::default()));
            if let AliasUndo::Added(roots) = undo {
                roots.insert(root);
            }
        });
    }

    pub(super) fn mark_escaping(&mut self, roots: &Roots) {
        for root in roots.iter() {
            if let MutableRoot::Local(binding) = root {
                self.escape(binding);
            }
        }
    }

    fn escape(&mut self, binding: LocalBindingId) {
        if self.escaped.contains(&binding) {
            return;
        }
        Rc::make_mut(&mut self.escaped).insert(binding);
        if let Some(fork) = self.forks.last_mut() {
            fork.arm.escaped.insert(binding);
        }
    }

    pub(super) fn scope_at_use(&self, roots: &Roots) -> PathScope {
        // Escapes travel with their arm's aliases at joins. Keep local identities
        // through copies and project their escape status only at the operation.
        roots.scope_at_use(&self.escaped)
    }

    pub(super) fn begin_fork(&mut self, arm_count: usize) {
        debug_assert_ne!(arm_count, 0);
        self.forks.push(Fork {
            arm_count,
            finished: 0,
            arm: ArmChanges::default(),
            aliases_at_exit: BTreeMap::new(),
            escaped_at_exit: BTreeSet::new(),
        });
    }

    pub(super) fn finish_arm(&mut self) {
        let fork = self
            .forks
            .last_mut()
            .expect("branch belongs to an open fork");
        debug_assert!(fork.finished < fork.arm_count);
        fork.finished += 1;
        let arm = std::mem::take(&mut fork.arm);

        for (binding, undo) in arm.aliases {
            let contribution = undo.rollback(binding, &mut self.aliases);
            match fork.aliases_at_exit.entry(binding) {
                Entry::Vacant(slot) => {
                    slot.insert(contribution);
                }
                Entry::Occupied(mut slot) => {
                    let joined = slot.get_mut();
                    joined.replacing_arms += contribution.replacing_arms;
                    joined.roots.extend(&contribution.roots);
                }
            }
        }
        for binding in arm.escaped {
            Rc::make_mut(&mut self.escaped).remove(&binding);
            fork.escaped_at_exit.insert(binding);
        }
    }

    pub(super) fn finish_fork(&mut self) {
        let fork = self.forks.pop().expect("join belongs to an open fork");
        debug_assert_eq!(fork.finished, fork.arm_count);

        // Apply through the enclosing arm so it can still restore its own entry.
        for (binding, exit) in fork.aliases_at_exit {
            if exit.replacing_arms == fork.arm_count {
                self.rebind(binding, exit.roots);
            } else {
                self.extend_alias(binding, exit.roots);
            }
        }
        for binding in fork.escaped_at_exit {
            self.escape(binding);
        }
    }
}

impl AliasUndo {
    fn rollback(self, binding: LocalBindingId, live: &mut Aliases) -> AliasContribution {
        match self {
            Self::Replaced(entry) => {
                let exit = match entry {
                    Some(roots) => live.insert(binding, roots),
                    None => live.remove(&binding),
                };
                AliasContribution {
                    replacing_arms: 1,
                    roots: exit.expect("a rebound alias has an exit value"),
                }
            }
            Self::Added(roots) => {
                live.get_mut(&binding)
                    .expect("extended alias exists")
                    .remove_additions(&roots);
                AliasContribution {
                    replacing_arms: 0,
                    roots,
                }
            }
        }
    }
}
