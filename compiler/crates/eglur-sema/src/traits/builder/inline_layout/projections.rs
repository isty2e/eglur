use super::summary::Inline;
use super::*;
use crate::signatures::TypeApplicationSite;
use crate::types::PayloadDependency;

#[cfg(test)]
mod tests;

#[derive(Hash, PartialEq, Eq)]
struct Demand {
    head: usize,
    bindings: BTreeMap<GenericParameterId, TypeId>,
}

type Children = Vec<(usize, Demand)>;

#[derive(Clone, Copy)]
struct Reach {
    // The shallowest active ancestor this subtree returns to, if any.
    back: Option<usize>,
    // Minimum component rank of every other head the subtree touches.
    floor: usize,
}

impl Reach {
    fn reusable(self, prefix_max: usize, active: &[Option<usize>]) -> bool {
        self.floor > prefix_max && self.back.is_none_or(|head| active[head].is_some())
    }
}

struct Frame {
    demand: Demand,
    incoming: Option<usize>,
    prefix_max: usize,
    reach: Reach,
    children: std::vec::IntoIter<(usize, Demand)>,
}

impl Frame {
    fn include(
        &mut self,
        site: usize,
        child: Reach,
        ranks: &[Option<usize>],
        active: &[Option<usize>],
        cyclic: &mut [bool],
    ) {
        self.reach.floor = self.reach.floor.min(child.floor);
        let Some(target) = child.back else {
            return;
        };
        cyclic[site] = true;
        if target == self.demand.head {
            return;
        }

        // The highest return subsumes all lower returns for marking this
        // path. Count the others in the floor so they still prevent reuse
        // while the result depends on multiple ancestors.
        let Some(previous) = self.reach.back else {
            self.reach.back = Some(target);
            return;
        };
        if previous != target {
            let other = if active[target] < active[previous] {
                self.reach.back = Some(target);
                previous
            } else {
                target
            };
            self.reach.floor = self.reach.floor.min(ranks[other].expect("active head"));
        }
    }
}

// A different prefix may turn a previously completed demand into a cycle.
// Reuse only if the same closing head remains active and no other visited
// head can be on the new prefix. Ordinary edges increase in component rank.
fn walk(
    root: Demand,
    ranks: &[Option<usize>],
    active: &mut [Option<usize>],
    cyclic: &mut [bool],
    mut expand: impl FnMut(&Demand) -> Result<Option<Children>, TraitEnvironmentError>,
) -> Result<bool, TraitEnvironmentError> {
    let mut completed = HashMap::<Demand, Reach>::new();
    let mut path = Vec::<Frame>::new();
    let mut next = Some((None, root));
    while let Some((incoming, demand)) = next.take() {
        let head = demand.head;
        let rank = ranks[head].expect("projection-reachable declaration");
        let prefix_max = path.last().map_or(0, |frame| frame.prefix_max);
        let known = if active[head].is_some() {
            Some(Reach {
                back: Some(head),
                floor: usize::MAX,
            })
        } else {
            completed
                .get(&demand)
                .copied()
                .filter(|r| r.reusable(prefix_max, active))
        };
        if let Some(reach) = known {
            path.last_mut()
                .expect("only descendants can repeat")
                .include(
                    incoming.expect("non-root edge"),
                    reach,
                    ranks,
                    active,
                    cyclic,
                );
        } else {
            let Some(children) = expand(&demand)? else {
                return Ok(false);
            };
            active[head] = Some(path.len());
            path.push(Frame {
                demand,
                incoming,
                prefix_max: prefix_max.max(rank),
                reach: Reach {
                    back: None,
                    floor: rank,
                },
                children: children.into_iter(),
            });
        }

        while let Some(frame) = path.last_mut() {
            if let Some((site, child)) = frame.children.next() {
                next = Some((Some(site), child));
                break;
            }
            let done = path.pop().expect("active frame");
            active[done.demand.head] = None;
            if let Some(parent) = path.last_mut() {
                parent.include(
                    done.incoming.expect("non-root edge"),
                    done.reach,
                    ranks,
                    active,
                    cyclic,
                );
                if done.reach.reusable(parent.prefix_max, active) {
                    completed.insert(done.demand, done.reach);
                }
            }
        }
    }
    Ok(true)
}

impl Layout {
    pub(super) fn check_projections(
        &self,
        signatures: &mut DeclarationSignatures,
        environment: &mut TraitEnvironment,
        ranks: &[Option<usize>],
        cyclic: &mut [bool],
    ) -> Result<bool, TraitEnvironmentError> {
        let inputs = self.projection_inputs(signatures.types())?;
        let mut active = vec![None; self.definitions.len()];
        for (owner, root) in self.projection_roots(signatures, ranks, &inputs)? {
            if !walk(root, ranks, &mut active, cyclic, |demand| {
                self.expand(owner, demand, signatures, environment, ranks, &inputs)
            })? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    // Slice backwards from projection identities through argument templates.
    // Forwarding an unrelated parameter along two paths (e.g. as Opt[U] and
    // Box[U]) must not create two new substitution contexts at every level.
    fn projection_inputs(
        &self,
        types: &CanonicalTypeStore,
    ) -> Result<HashSet<GenericParameterId>, TypeStoreError> {
        let mut sources = HashMap::<&GenericParameterId, Vec<TypeId>>::new();
        let mut pending = Vec::new();
        for definition in &self.definitions {
            pending.extend(definition.projections.iter().map(|&(_, ty)| ty));
            for edge in &definition.edges {
                let formals = &self.definitions[edge.target].parameters;
                for (formal, &actual) in formals.iter().zip(types.substitution(edge.arguments)?) {
                    sources.entry(formal).or_default().push(actual);
                }
            }
        }

        let mut seen = HashSet::new();
        let mut inputs = HashSet::new();
        while let Some(ty) = pending.pop() {
            if !seen.insert(ty) {
                continue;
            }
            if let TypeKind::GenericParameter(parameter) = types.kind(ty)? {
                inputs.insert(parameter.clone());
                if let Some(arguments) = sources.remove(parameter) {
                    pending.extend(arguments);
                }
                continue;
            }
            for child in types.payload_dependencies(ty)? {
                match child {
                    PayloadDependency::Type(child) => pending.push(child),
                    PayloadDependency::Projection(projection) => {
                        pending.push(projection.base());
                        pending.extend(types.substitution(projection.trait_ref().substitution())?);
                    }
                }
            }
        }
        Ok(inputs)
    }

    fn demand(
        &self,
        head: usize,
        arguments: &[TypeId],
        inputs: &HashSet<GenericParameterId>,
    ) -> Demand {
        let bindings = self.definitions[head]
            .parameters
            .iter()
            .zip(arguments)
            .filter(|(formal, _)| inputs.contains(*formal))
            .map(|(formal, &actual)| (formal.clone(), actual))
            .collect();
        Demand { head, bindings }
    }

    fn projection_roots(
        &self,
        signatures: &DeclarationSignatures,
        ranks: &[Option<usize>],
        inputs: &HashSet<GenericParameterId>,
    ) -> Result<Vec<(DefId, Demand)>, TypeStoreError> {
        let mut roots = Vec::new();
        for (head, definition) in self.definitions.iter().enumerate() {
            if !definition.projections.is_empty()
                && let CanonicalTarget::Source(owner) = definition.target
            {
                roots.push((
                    owner,
                    Demand {
                        head,
                        bindings: BTreeMap::new(),
                    },
                ));
            }
        }
        let mut visited = HashSet::new();
        for application in signatures.type_applications() {
            let TypeApplicationSite::Source {
                owner, occurrence, ..
            } = application.site()
            else {
                continue;
            };
            if matches!(
                signatures.source_declaration(*owner),
                FactState::Poisoned(_)
            ) {
                continue;
            }
            let FactState::Known(value) = signatures.occurrence(*occurrence) else {
                continue;
            };
            let Some(ty) = value.canonical_type() else {
                continue;
            };
            let mut pending = vec![ty];
            while let Some(ty) = pending.pop() {
                if !visited.insert((*owner, ty)) {
                    continue;
                }
                match self.inline(signatures.types(), ty)? {
                    Inline::Children(items) => pending.extend(items),
                    Inline::Application { target, arguments } => {
                        let actuals = signatures.types().substitution(arguments)?;
                        if ranks[target].is_some()
                            && !self.definitions[target].parameters.is_empty()
                        {
                            roots.push((*owner, self.demand(target, actuals, inputs)));
                        }
                        pending.extend(actuals);
                    }
                    Inline::Leaf | Inline::Parameter(_) | Inline::Projection => {}
                }
            }
        }

        Ok(roots)
    }

    fn expand(
        &self,
        owner: DefId,
        demand: &Demand,
        signatures: &mut DeclarationSignatures,
        environment: &mut TraitEnvironment,
        ranks: &[Option<usize>],
        inputs: &HashSet<GenericParameterId>,
    ) -> Result<Option<Children>, TraitEnvironmentError> {
        let definition = &self.definitions[demand.head];
        let mut projected = Vec::new();
        for &(site, projection) in &definition.projections {
            let ty = signatures
                .types_mut()
                .substitute(projection, &demand.bindings)?;
            let value = match environment.normalize_for_owner(owner, signatures, ty)? {
                TraitNormalization::Normalized(value) | TraitNormalization::Symbolic(value) => {
                    value
                }
                TraitNormalization::Poisoned(_) => continue,
                TraitNormalization::InvalidArgument(_)
                | TraitNormalization::Unsatisfied(_)
                | TraitNormalization::Ambiguous(_)
                | TraitNormalization::Cyclic(_) => return Ok(None),
            };
            self.projected_edges(signatures.types(), site, value, &mut projected)?;
        }

        let types = signatures.types_mut();
        let mut children = Vec::new();
        for (edges, substitute) in [(&definition.edges, true), (&projected, false)] {
            for edge in edges {
                if ranks[edge.target].is_none() {
                    continue;
                }
                let arguments = types.substitution(edge.arguments)?;
                let mut child = self.demand(edge.target, arguments, inputs);
                // A projection result is already in the root's environment.
                if substitute {
                    for actual in child.bindings.values_mut() {
                        *actual = types.substitute(*actual, &demand.bindings)?;
                    }
                }
                children.push((edge.site, child));
            }
        }
        Ok(Some(children))
    }

    fn projected_edges(
        &self,
        types: &CanonicalTypeStore,
        site: usize,
        value: TypeId,
        edges: &mut Vec<Edge>,
    ) -> Result<(), TypeStoreError> {
        let mut pending = vec![value];
        let mut seen = HashSet::new();
        while let Some(ty) = pending.pop() {
            if !seen.insert(ty) {
                continue;
            }
            match self.inline(types, ty)? {
                Inline::Children(items) => pending.extend(items),
                Inline::Application { target, arguments } => {
                    edges.push(Edge {
                        site,
                        target,
                        arguments,
                    });
                    let parameters = &self.definitions[target].parameters;
                    for (formal, &actual) in parameters.iter().zip(types.substitution(arguments)?) {
                        if self.stored.contains(formal) {
                            pending.push(actual);
                        }
                    }
                }
                // A remaining projection is symbolic in this substitution context.
                Inline::Projection | Inline::Leaf | Inline::Parameter(_) => {}
            }
        }
        Ok(())
    }
}
