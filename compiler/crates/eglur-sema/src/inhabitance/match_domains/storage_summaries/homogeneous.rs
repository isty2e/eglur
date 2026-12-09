//! Keep shared operands within a declaration. At a type application, substitute
//! only the formal slots that contributed to the declaration's product or sum.

use std::collections::{HashMap, HashSet};

use super::{Fold, Formula, Possibility, Term, Transfer, storage_parameters};
use crate::{DeclarationSignatures, DefId, GenericParameterId};

use Possibility::{Impossible, Possible, Unclassified};

#[derive(Clone, Copy, Eq, PartialEq)]
enum Operand {
    Constant(Possibility),
    Parameter(DefId),
    Group(usize),
}

#[derive(Clone, Copy, Eq, PartialEq)]
enum CompactShape {
    // A cycle-cut input is unavailable; an available opaque input carries Unclassified.
    Direct(Option<Operand>),
    Clamped,
}

impl CompactShape {
    fn of(transfer: Option<Transfer>) -> Self {
        let Some(transfer) = transfer else {
            return Self::Direct(None);
        };
        match transfer.parameter {
            None => Self::Direct(Some(Operand::Constant(transfer.low))),
            Some(id) if transfer.low == Impossible && transfer.high == Possible => {
                Self::Direct(Some(Operand::Parameter(id)))
            }
            Some(_) => Self::Clamped,
        }
    }
}

struct Group {
    op: Fold,
    constant: Possibility,
    children: Box<[Operand]>,
    high: Possibility,
}

struct DeclarationFold {
    op: Fold,
    constant: Possibility,
    slots: Box<[usize]>,
}

#[derive(Default)]
pub(super) struct HomogeneousFolds {
    overrides: HashMap<Term, Option<Operand>>,
    groups: Vec<Group>,
    declarations: HashMap<DefId, DeclarationFold>,
}

impl HomogeneousFolds {
    pub(super) fn at_root(&self, root: Term) -> Possibility {
        self.overrides
            .get(&root)
            .copied()
            .flatten()
            .map_or(Unclassified, |operand| self.high(operand))
    }

    fn high(&self, operand: Operand) -> Possibility {
        match operand {
            Operand::Constant(value) => value,
            Operand::Parameter(_) => Possible,
            Operand::Group(id) => self.groups[id].high,
        }
    }

    fn operand(&self, term: &Term, completed: &HashMap<Term, Option<Transfer>>) -> Option<Operand> {
        if let Some(&value) = self.overrides.get(term) {
            return value;
        }
        match CompactShape::of(completed.get(term).copied().flatten()) {
            CompactShape::Direct(operand) => operand,
            CompactShape::Clamped => unreachable!("completed clamps have an explicit operand"),
        }
    }

    pub(super) fn complete(
        &mut self,
        term: Term,
        formula: &Formula,
        transfer: Option<Transfer>,
        completed: &HashMap<Term, Option<Transfer>>,
        signatures: &DeclarationSignatures,
    ) {
        let compact = CompactShape::of(transfer);
        // A compact fold can lose distinct parameters at a join. A single input
        // can pass that loss on only if it already has an override.
        let needs_fold = match (compact, formula) {
            (_, Formula::Leaf(_)) => return,
            (CompactShape::Clamped, _) => true,
            (
                CompactShape::Direct(Some(Operand::Constant(Unclassified))),
                Formula::Fold(_, terms),
            ) => terms.len() >= 2,
            (
                CompactShape::Direct(Some(Operand::Constant(Unclassified))),
                Formula::Apply { .. },
            ) => true,
            _ => false,
        };
        if !needs_fold
            && (self.overrides.is_empty()
                || !formula
                    .inputs()
                    .iter()
                    .any(|t| self.overrides.contains_key(t)))
        {
            return;
        }

        let operand = match formula {
            Formula::Leaf(_) => unreachable!(),
            Formula::CatalogFact(t) => Some(
                self.operand(t, completed)
                    .unwrap_or(Operand::Constant(Unclassified)),
            ),
            Formula::Fold(op, terms) => terms
                .iter()
                .map(|t| self.operand(t, completed))
                .collect::<Option<Vec<_>>>()
                .map(|operands| self.fold(*op, op.identity(), operands)),
            Formula::Apply { owner, inputs } => self.apply(*owner, inputs, completed, signatures),
        };
        if compact != CompactShape::Direct(operand) {
            self.overrides.insert(term, operand);
        }
        if let (Term::Declaration(owner), Some(Operand::Group(id))) = (term, operand)
            && let Some(parameters) = storage_parameters(signatures, owner)
            && let Some(declaration) = self.declaration_fold(id, parameters)
        {
            self.declarations.insert(owner, declaration);
        }
    }

    fn fold(&mut self, op: Fold, mut constant: Possibility, mut operands: Vec<Operand>) -> Operand {
        operands.retain(|operand| match operand {
            Operand::Constant(value) => {
                constant = op.combine(constant, *value);
                false
            }
            _ => true,
        });
        if operands.is_empty() || constant == op.absorbing() {
            return Operand::Constant(constant);
        }
        if constant == op.identity() && operands.iter().all(|&operand| operand == operands[0]) {
            return operands[0];
        }

        // Keep only same-operation subgroups. A sibling can still decide the result
        // even when an alternating subexpression cannot be summarized.
        operands.retain(|operand| {
            if let Operand::Group(id) = *operand
                && self.groups[id].op != op
            {
                constant = op.combine(constant, Unclassified);
                false
            } else {
                true
            }
        });
        if operands.is_empty() {
            return Operand::Constant(constant);
        }
        let high = operands.iter().fold(constant, |value, &operand| {
            op.combine(value, self.high(operand))
        });
        let id = self.groups.len();
        self.groups.push(Group {
            op,
            constant,
            children: operands.into(),
            high,
        });
        Operand::Group(id)
    }

    fn declaration_fold(
        &self,
        root: usize,
        parameters: &[GenericParameterId],
    ) -> Option<DeclarationFold> {
        let op = self.groups[root].op;
        let mut constant = op.identity();
        let mut needed = HashSet::new();
        let mut visited = HashSet::new();
        let mut pending = vec![Operand::Group(root)];
        while let Some(operand) = pending.pop() {
            match operand {
                Operand::Parameter(id) => {
                    needed.insert(id);
                }
                Operand::Constant(value) => constant = op.combine(constant, value),
                Operand::Group(id) if visited.insert(id) => {
                    let group = &self.groups[id];
                    debug_assert!(group.op == op);
                    constant = op.combine(constant, group.constant);
                    pending.extend_from_slice(&group.children);
                }
                Operand::Group(_) => {}
            }
        }

        let slots = parameters
            .iter()
            .enumerate()
            .filter_map(|(slot, parameter)| match parameter {
                GenericParameterId::Source(id) if needed.remove(id) => Some(slot),
                _ => None,
            })
            .collect();
        needed.is_empty().then_some(DeclarationFold {
            op,
            constant,
            slots,
        })
    }

    fn apply(
        &mut self,
        owner: DefId,
        inputs: &[Term],
        completed: &HashMap<Term, Option<Transfer>>,
        signatures: &DeclarationSignatures,
    ) -> Option<Operand> {
        let (callee, arguments) = inputs.split_first()?;
        match self.operand(callee, completed)? {
            Operand::Group(_) => {
                let declaration = self.declarations.get(&owner)?;
                let actuals = declaration
                    .slots
                    .iter()
                    .map(|&slot| self.operand(arguments.get(slot)?, completed))
                    .collect::<Option<Vec<_>>>()?;
                Some(self.fold(declaration.op, declaration.constant, actuals))
            }
            Operand::Parameter(id) => {
                let slot = storage_parameters(signatures, owner)?
                    .iter()
                    .position(|p| *p == GenericParameterId::Source(id))?;
                self.operand(arguments.get(slot)?, completed)
            }
            constant @ Operand::Constant(_) => {
                storage_parameters(signatures, owner).map(|_| constant)
            }
        }
    }
}
