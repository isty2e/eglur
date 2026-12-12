use std::collections::{BTreeMap, HashMap};

use super::flow::{FlowState, Slot};
use super::roots::{RootMaps, Roots};
use super::routes::Routes;
use crate::body_types::{MatchArmControl, MatchTest};

/// Selection is confined to this match. Enclosing maps are constants from
/// the point of view of its partition, and survive projection at the join.
pub(super) struct Search {
    layer: usize,
    cells: usize,
    live: Routes,
    exits: Exits,
    stopped_escapes: Roots,
}

pub(super) struct Arm {
    matched: Routes,
    certain: Routes,
    partial: Routes,
    falls_through: bool,
}

impl Search {
    pub(super) fn begin(state: &mut FlowState, controls: &[MatchArmControl]) -> Self {
        let cells = controls
            .iter()
            .flat_map(|arm| &arm.tests)
            .map(|test| test.end)
            .max()
            .unwrap_or(1);
        state.checkpoint();
        Self {
            layer: state.active.len(),
            cells,
            live: Routes::All,
            exits: Exits::default(),
            stopped_escapes: Roots::default(),
        }
    }

    pub(super) fn enter(
        &mut self,
        state: &mut FlowState,
        control: Option<&MatchArmControl>,
        falls_through: bool,
    ) -> Arm {
        // Padding the last cell duplicates its membership in every test.
        let width = self.cells.next_power_of_two();
        let mut certain = Routes::None;
        let mut partial = Routes::None;
        if let Some(entry) = control.filter(|entry| !entry.tests.is_empty()) {
            for &test in &entry.tests {
                let interval = Routes::interval(
                    self.layer,
                    width,
                    MatchTest {
                        end: if test.end == self.cells {
                            width
                        } else {
                            test.end
                        },
                        ..test
                    },
                );
                let set = if test.partial {
                    &mut partial
                } else {
                    &mut certain
                };
                *set = set.union(&interval);
            }
        } else {
            partial = Routes::All;
        }
        let test = certain.union(&partial);
        let (matched, missed) = self.live.partition(&test);
        let matched = if control.is_some_and(|arm| !arm.can_enter()) {
            Routes::None
        } else {
            if !falls_through {
                self.live = if matches!(partial, Routes::None) {
                    missed
                } else {
                    self.live.partition(&certain).1
                };
            }
            matched
        };

        // A lexical visit of a dead arm still checks its written operations.
        // It cannot contribute either a normal exit or a guard update.
        state.active.push(if matches!(matched, Routes::None) {
            test.clone()
        } else {
            matched.clone()
        });
        state.checkpoint();
        Arm {
            matched,
            certain,
            partial,
            falls_through,
        }
    }

    pub(super) fn leave(&mut self, state: &mut FlowState, arm: Arm, result: Option<Roots>) {
        // A return exposes its operand even though control and alias bindings
        // do not reach the join. Keep that fact out of the next guard.
        if result.is_none() {
            let escaped = state.escaped();
            let exposed =
                state
                    .maps
                    .project(escaped, self.layer, &arm.matched, &mut HashMap::new());
            self.stopped_escapes = state.maps.union(self.stopped_escapes, exposed);
        }
        let mut body = state.rollback();
        let guard = state.rollback();
        state.active.pop();
        if matches!(arm.matched, Routes::None) {
            return;
        }

        for (slot, after_guard) in guard {
            let before = state.read(slot).expect("guard changed an outer slot");
            if arm.falls_through {
                self.exits.flush(slot, before);
                let mut next = before;
                if !matches!(arm.partial, Routes::None) {
                    let hit = state.maps.union(before, after_guard);
                    next = state.maps.assign(&arm.partial, before, hit);
                }
                // A complete alternative wins over any partial test on the same cell.
                let next = state.maps.assign(&arm.certain, next, after_guard);
                state.write(slot, next);
            }
            body.entry(slot).or_insert(after_guard);
        }

        if let Some(result) = result {
            for (slot, value) in body {
                // A binding introduced by the pattern or guard ends with its arm.
                if let Some(current) = state.read(slot) {
                    self.exits.override_at_exit(slot, current, value);
                }
            }
            self.exits.select(arm.matched, result);
        }
    }

    pub(super) fn finish(self, state: &mut FlowState) -> Roots {
        let result = self.exits.finish(state, self.layer);
        state.mark_escaping(self.stopped_escapes);
        result
    }
}

#[derive(Default)]
struct Exits {
    selected: Vec<Routes>,
    since: BTreeMap<Slot, usize>,
    intervals: Vec<Interval>,
}

struct Interval {
    slot: Option<Slot>,
    value: Roots,
    start: usize,
    end: usize,
}

impl Exits {
    // A binding only changes at its own writes. Account for the normal exits
    // since its last change, without scanning all bindings at each arm.
    fn flush(&mut self, slot: Slot, value: Roots) {
        let end = self.selected.len();
        let start = self.since.insert(slot, end).unwrap_or_default();
        if start < end {
            self.intervals.push(Interval {
                slot: Some(slot),
                value,
                start,
                end,
            });
        }
    }

    fn override_at_exit(&mut self, slot: Slot, before: Roots, chosen: Roots) {
        self.flush(slot, before);
        let start = self.selected.len();
        self.intervals.push(Interval {
            slot: Some(slot),
            value: chosen,
            start,
            end: start + 1,
        });
        self.since.insert(slot, start + 1);
    }

    fn select(&mut self, matched: Routes, value: Roots) {
        let start = self.selected.len();
        if !value.is_empty() {
            self.intervals.push(Interval {
                slot: None,
                value,
                start,
                end: start + 1,
            });
        }
        self.selected.push(matched);
    }

    fn finish(mut self, state: &mut FlowState, layer: usize) -> Roots {
        for slot in self.since.keys().copied().collect::<Vec<_>>() {
            self.flush(slot, state.read(slot).expect("live slot at match exit"));
        }
        state.rollback();
        let mut joined = self.project(&mut state.maps, layer);
        let result = joined.remove(&None).unwrap_or_default();
        for (slot, value) in joined {
            state.write(slot.expect("outer slot"), value);
        }
        result
    }

    // Decompose each time interval into aligned groups of selected arms.
    // Every request for a group sees the same mask, so copies of a fragmented
    // value share its projection even when writes and exits are interleaved.
    fn project(mut self, maps: &mut RootMaps, layer: usize) -> BTreeMap<Option<Slot>, Roots> {
        let mut joined = BTreeMap::new();
        // All recorded intervals contain a selected exit. Uniform values
        // therefore contribute without consulting any mask, including values
        // that depend only on an enclosing match.
        self.intervals.retain(|interval| {
            if maps.varies_on(interval.value, layer) {
                return true;
            }
            let total = joined.entry(interval.slot).or_default();
            *total = maps.union(*total, interval.value);
            false
        });

        if self.intervals.is_empty() {
            return joined;
        }
        let size = self.selected.len().next_power_of_two();
        let mut masks = vec![Routes::None; size * 2];
        for (slot, mask) in masks[size..].iter_mut().zip(self.selected) {
            *slot = mask;
        }
        for i in (1..size).rev() {
            masks[i] = masks[2 * i].union(&masks[2 * i + 1]);
        }

        let mut groups = vec![Vec::new(); masks.len()];
        for interval in &self.intervals {
            let (mut l, mut r) = (size + interval.start, size + interval.end);
            while l < r {
                if l % 2 == 1 {
                    groups[l].push(interval);
                    l += 1;
                }
                if r % 2 == 1 {
                    r -= 1;
                    groups[r].push(interval);
                }
                l /= 2;
                r /= 2;
            }
        }

        for (mask, requests) in masks.iter().zip(groups) {
            let mut memo = HashMap::new();
            for request in requests {
                let value = maps.project(request.value, layer, mask, &mut memo);
                let total = joined.entry(request.slot).or_default();
                *total = maps.union(*total, value);
            }
        }
        joined
    }
}
