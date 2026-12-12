use super::*;
use std::cmp::Reverse;

#[derive(Clone, Copy)]
struct Site<'hir> {
    name: &'hir str,
    local: usize,
    origin: OriginId,
    ty: TypeId,
    path: Option<usize>,
    order: usize,
}

// A path needs only its departures from the first alternative. Departing
// later in source order precedes departing earlier; within one choice the
// lower alternative number wins. A duplicate needs at most two such paths.
type Step = (Reverse<usize>, usize);

struct Departure {
    step: Step,
    parent: Option<usize>,
}

pub(in super::super) struct Choice<'hir> {
    number: usize,
    alternative: usize,
    parent: Option<usize>,
    prefix: Vec<Site<'hir>>,
    union: Vec<Site<'hir>>,
}

pub(in super::super) enum BindingFailure {
    Duplicate,
    Missing,
    Extra,
    Type(TypeId, TypeId),
}

pub(in super::super) struct Failure<'hir> {
    pub(in super::super) kind: BindingFailure,
    pub(in super::super) name: &'hir str,
    pub(in super::super) origin: OriginId,
}

#[derive(Default)]
pub(in super::super) struct Alternatives<'hir> {
    choices: usize,
    path: Option<usize>,
    paths: Vec<Departure>,
    current: Vec<Site<'hir>>,
    base: Option<usize>,
    count: usize,
    positions: Vec<Option<usize>>,
    duplicate: Option<(Vec<Step>, Site<'hir>)>,
    mismatch: Option<Failure<'hir>>,
}

impl<'hir> Alternatives<'hir> {
    pub(in super::super) fn bind(
        &mut self,
        id: LocalBindingId,
        name: &'hir eglur_hir::Name,
        ty: TypeId,
    ) {
        // The resolver allocates one contiguous group in first-introduction order.
        let local = id.local() as usize;
        let local = local - *self.base.get_or_insert(local);
        self.current.push(Site {
            name: name.text().expect("resolved binding"),
            local,
            origin: name.origin(),
            ty,
            path: self.path,
            order: self.count,
        });
        self.count += 1;
    }

    pub(in super::super) fn begin(&mut self) -> Choice<'hir> {
        self.choices += 1;
        Choice {
            number: self.choices,
            alternative: 0,
            parent: self.path,
            prefix: std::mem::take(&mut self.current),
            union: Vec::new(),
        }
    }

    fn departures(&self, mut path: Option<usize>) -> Vec<Step> {
        let mut result = Vec::new();
        while let Some(index) = path {
            let node = &self.paths[index];
            result.push(node.step);
            path = node.parent;
        }
        result.reverse();
        result
    }

    fn record_duplicate(&mut self, first: Site<'hir>, later: Site<'hir>) {
        let mut path = self.departures(first.path);
        let right = self.departures(later.path);
        let shared = path.iter().zip(&right).take_while(|(a, b)| a == b).count();
        path.extend_from_slice(&right[shared..]);
        if self
            .duplicate
            .as_ref()
            .is_none_or(|(old, site)| (&path, later.order) < (old, site.order))
        {
            self.duplicate = Some((path, later));
        }
    }

    // The entries in a sequence come from independent subpatterns. A choice
    // contributes just one witness per possible name, even on invalid input.
    fn collapse_sequence(&mut self) {
        let mut end = 0;
        for i in 0..self.current.len() {
            let site = self.current[i];
            if self.positions.len() <= site.local {
                self.positions.resize(site.local + 1, None);
            }
            if let Some(index) = self.positions[site.local] {
                let earlier = self.current[index];
                self.record_duplicate(earlier, site);
                if self.departures(site.path) < self.departures(earlier.path) {
                    self.current[index] = site;
                }
            } else {
                self.positions[site.local] = Some(end);
                self.current[end] = site;
                end += 1;
            }
        }
        self.current.truncate(end);
        for site in &self.current {
            self.positions[site.local] = None;
        }
    }

    pub(in super::super) fn finish_branch(
        &mut self,
        choice: &mut Choice<'hir>,
        origin: OriginId,
        more: bool,
    ) {
        self.collapse_sequence();
        if choice.alternative == 0 {
            choice.union = std::mem::take(&mut self.current);
        } else {
            if self.mismatch.is_none() {
                for (i, site) in self.current.iter().enumerate() {
                    self.positions[site.local] = Some(i);
                }
                let mut different = None;
                let mut types = None;
                for site in &choice.union {
                    if let Some(i) = self.positions[site.local].take() {
                        let later = self.current[i];
                        if site.ty != later.ty {
                            select(
                                &mut types,
                                later.name,
                                later.origin,
                                BindingFailure::Type(site.ty, later.ty),
                            );
                        }
                    } else {
                        select(&mut different, site.name, origin, BindingFailure::Missing);
                    }
                }
                for site in &self.current {
                    if self.positions[site.local].take().is_some() {
                        select(
                            &mut different,
                            site.name,
                            site.origin,
                            BindingFailure::Extra,
                        );
                    }
                }
                self.mismatch = different.or(types);
            }
            if self.mismatch.is_some() {
                // Keep witnesses for duplicate checks outside an invalid
                // choice. Deduplicate once, not after each new alternative.
                choice.union.append(&mut self.current);
            } else {
                self.current.clear();
            }
        }
        self.path = choice.parent;
        if more {
            choice.alternative += 1;
            self.path = Some(self.paths.len());
            self.paths.push(Departure {
                step: (Reverse(choice.number), choice.alternative),
                parent: choice.parent,
            });
        } else {
            if self.mismatch.is_some() {
                choice
                    .union
                    .retain(|site| self.positions[site.local].replace(0).is_none());
                for site in &choice.union {
                    self.positions[site.local] = None;
                }
            }
            self.current = std::mem::take(&mut choice.prefix);
            self.current.append(&mut choice.union);
        }
    }

    pub(in super::super) fn has_choices(&self) -> bool {
        self.choices != 0
    }

    pub(in super::super) fn failure(mut self) -> Option<Failure<'hir>> {
        self.collapse_sequence();
        self.duplicate
            .map(|(_, site)| Failure {
                kind: BindingFailure::Duplicate,
                name: site.name,
                origin: site.origin,
            })
            .or(self.mismatch)
    }
}

fn select<'hir>(
    candidate: &mut Option<Failure<'hir>>,
    name: &'hir str,
    origin: OriginId,
    kind: BindingFailure,
) {
    if candidate.as_ref().is_none_or(|old| name < old.name) {
        *candidate = Some(Failure { name, origin, kind });
    }
}
