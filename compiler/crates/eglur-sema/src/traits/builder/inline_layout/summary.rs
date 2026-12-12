use super::*;
use crate::declaration_graph::component_indices;

pub(super) enum Inline<'a> {
    Leaf,
    Children(&'a [TypeId]),
    Parameter(&'a GenericParameterId),
    Application { target: usize, arguments: SubstId },
    Projection,
}

impl Layout {
    pub(super) fn inline<'a>(
        &self,
        types: &'a CanonicalTypeStore,
        ty: TypeId,
    ) -> Result<Inline<'a>, TypeStoreError> {
        use IntrinsicNominal as Intrinsic;

        Ok(match types.kind(ty)? {
            TypeKind::Tuple(items) | TypeKind::ErrorUnion(items) => Inline::Children(items),
            TypeKind::Nominal { head, substitution } => match head {
                NominalHead::Intrinsic(Intrinsic::Opt | Intrinsic::Res) => {
                    Inline::Children(types.substitution(*substitution)?)
                }
                // Illegal Own positions are diagnosed before collecting storage.
                NominalHead::Intrinsic(Intrinsic::Box | Intrinsic::Own) => Inline::Leaf,
                NominalHead::Declaration(target) => {
                    // Only structural definitions contribute storage. Catalog handles
                    // have opaque nominal signatures, even with generic arguments.
                    match self.index.get(target) {
                        Some(&target) => Inline::Application {
                            target,
                            arguments: *substitution,
                        },
                        None => Inline::Leaf,
                    }
                }
            },
            TypeKind::GenericParameter(parameter) => Inline::Parameter(parameter),
            TypeKind::AssociatedProjection(_) => Inline::Projection,
            TypeKind::Never
            | TypeKind::Primitive(_)
            | TypeKind::SelfType(_)
            | TypeKind::Callable { .. }
            | TypeKind::Reference { .. }
            | TypeKind::RawPointer { .. } => Inline::Leaf,
        })
    }

    // A formal reaching storage enables its argument at every pending use.
    // The argument keeps the caller's site: no edge ever goes from the
    // generic declaration to the union of its callers' actual arguments.
    pub(super) fn summarize(&mut self, types: &CanonicalTypeStore) -> Result<(), TypeStoreError> {
        let mut waiting = HashMap::<GenericParameterId, Vec<(usize, TypeId)>>::new();
        let mut pending: Vec<_> = self
            .storage
            .iter()
            .enumerate()
            .map(|(site, field)| (site, field.ty))
            .collect();
        let mut seen = HashSet::new();
        while let Some((site, ty)) = pending.pop() {
            if !seen.insert((site, ty)) {
                continue;
            }
            let owner = self.storage[site].owner;
            match self.inline(types, ty)? {
                Inline::Leaf => {}
                Inline::Children(items) => pending.extend(items.iter().map(|&item| (site, item))),
                Inline::Projection => self.definitions[owner].projections.push((site, ty)),
                Inline::Parameter(parameter) => {
                    if self.stored.insert(parameter.clone())
                        && let Some(uses) = waiting.remove(parameter)
                    {
                        pending.extend(uses);
                    }
                }
                Inline::Application { target, arguments } => {
                    self.definitions[owner].edges.push(Edge {
                        site,
                        target,
                        arguments,
                    });
                    let parameters = &self.definitions[target].parameters;
                    for (formal, &actual) in parameters.iter().zip(types.substitution(arguments)?) {
                        if self.stored.contains(formal) {
                            pending.push((site, actual));
                        } else {
                            waiting
                                .entry(formal.clone())
                                .or_default()
                                .push((site, actual));
                        }
                    }
                }
            }
        }
        Ok(())
    }

    // An edge is cyclic exactly when both ends are in the same SCC. Reuse
    // the reverse graph to find declarations that can reach a projection.
    pub(super) fn classify(&self, cyclic: &mut [bool]) -> Vec<Option<usize>> {
        let mut forward = vec![Vec::new(); self.definitions.len()];
        let mut reverse = vec![Vec::new(); self.definitions.len()];
        let mut pending = Vec::new();
        for (owner, definition) in self.definitions.iter().enumerate() {
            if !definition.projections.is_empty() {
                pending.push(owner);
            }
            for edge in &definition.edges {
                forward[owner].push(edge.target);
                reverse[edge.target].push(owner);
            }
        }
        let components = component_indices(&forward, &reverse);
        for (owner, definition) in self.definitions.iter().enumerate() {
            for edge in &definition.edges {
                if components[owner] == components[edge.target] {
                    cyclic[edge.site] = true;
                }
            }
        }

        let mut ranks = vec![None; self.definitions.len()];
        while let Some(node) = pending.pop() {
            if ranks[node].is_none() {
                ranks[node] = Some(components[node] + 1);
                pending.extend(reverse[node].iter().copied());
            }
        }
        ranks
    }
}
