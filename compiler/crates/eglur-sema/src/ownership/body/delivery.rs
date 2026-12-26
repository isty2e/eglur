use super::*;
use crate::ControlTransferKind;

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub(super) struct Witness {
    start: eglur_source::ByteOffset,
    origin: OriginId,
}

#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub(super) enum Handoff {
    #[default]
    Supplied,
    Withheld(Witness),
}

impl Handoff {
    pub(super) fn require(&mut self, other: Self) {
        *self = match (*self, other) {
            (Self::Withheld(a), Self::Withheld(b)) => Self::Withheld(a.min(b)),
            (Self::Supplied, value) | (value, Self::Supplied) => value,
        };
    }
}

pub(super) enum Acquisition {
    Established(ControlRegionKey),
    Withheld(Witness),
}

// A failed handoff can leave a usable state. A match needing that value
// cannot select an arm, so its dependent routes lose the state as well.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub(super) enum Route {
    Absent,
    #[default]
    Present,
    Blocked(Witness),
}

impl Route {
    pub(super) fn restrict(self, possible: bool) -> Self {
        if possible { self } else { Self::Absent }
    }

    pub(super) fn requiring(self, subject: Handoff) -> Self {
        match (self, subject) {
            (Self::Present, Handoff::Withheld(cause)) => Self::Blocked(cause),
            _ => self,
        }
    }

    pub(super) fn join(self, other: Self) -> Self {
        match (self, other) {
            (Self::Blocked(a), Self::Blocked(b)) => Self::Blocked(a.min(b)),
            (Self::Blocked(cause), _) | (_, Self::Blocked(cause)) => Self::Blocked(cause),
            (Self::Present, _) | (_, Self::Present) => Self::Present,
            (Self::Absent, Self::Absent) => Self::Absent,
        }
    }
}

struct Collector {
    region: ControlRegionKey,
    checked: Option<usize>,
    exits: RecoverableExits,
    route: Route,
    handoff: Handoff,
}

#[derive(Default)]
pub(super) struct Collectors {
    stack: Vec<Collector>,
}

impl Collectors {
    pub(super) fn enter(&mut self, region: ControlRegionKey, state: &FlowState) {
        let checked = match region {
            ControlRegionKey::Checked(_) => Some(self.stack.len()),
            _ => self.stack.last().and_then(|frame| frame.checked),
        };
        self.stack.push(Collector {
            region,
            checked,
            exits: RecoverableExits::begin(state),
            route: Route::Absent,
            handoff: Handoff::Supplied,
        });
    }

    pub(super) fn finish(&mut self, state: &mut FlowState, flow: &mut ExpressionFlow) {
        let frame = self.stack.pop().expect("active result or checked block");
        let normal = state.has_input();
        if !normal && frame.route == Route::Present {
            *flow = ExpressionFlow::default();
        }
        state.route = state.route.join(frame.route);
        if state.has_input() {
            frame.exits.finish(state, normal);
            flow.handoff.require(frame.handoff);
        }
    }

    fn recipient(
        &mut self,
        kind: ControlTransferKind,
        target: &ControlRegionKey,
    ) -> Result<&mut Collector, OwnershipAnalysisError> {
        let index = match (kind, target) {
            (ControlTransferKind::QuestionShortCircuit, ControlRegionKey::Result(_)) => {
                self.stack.len().checked_sub(1)
            }
            (ControlTransferKind::CheckedFault(_), ControlRegionKey::Checked(_)) => {
                self.stack.last().and_then(|frame| frame.checked)
            }
            _ => None,
        };
        index
            .and_then(|i| self.stack.get_mut(i))
            .filter(|frame| frame.region == *target)
            .ok_or_else(|| OwnershipAnalysisError::MissingExitCollector(target.clone()))
    }
}

impl BodyAnalyzer<'_> {
    pub(super) fn reject_borrow(&mut self, origin: OriginId) -> Handoff {
        self.failures.push(OwnershipFailure::at(
            self.owner,
            origin,
            OwnershipCause::TransferFromBorrow,
        ));
        Handoff::Withheld(Witness {
            start: self.hir.origin(origin).source().range().start(),
            origin,
        })
    }

    pub(super) fn check_side_exits(
        &mut self,
        key: ExpressionKey,
        origin: OriginId,
        state: &FlowState,
        handoff: Handoff,
        collectors: &mut Collectors,
    ) -> Result<(), OwnershipAnalysisError> {
        if state.route == Route::Absent {
            return Ok(());
        }
        for transfer in self
            .body_types
            .transfers_from(&ControlTransferSource::Expression(key))
        {
            let leaving = state
                .has_input()
                .then(|| self.check_exit_obligations(transfer, origin, false, state));
            if transfer.kind() == ControlTransferKind::MatchGuardFalse {
                continue;
            }
            let frame = collectors.recipient(transfer.kind(), transfer.target())?;
            frame.route = frame.route.join(state.route);
            if let Some(leaving) = leaving {
                frame.exits.include(state, leaving);
                if transfer.kind() == ControlTransferKind::QuestionShortCircuit {
                    frame.handoff.require(handoff);
                }
            }
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::NumericFaultCause;
    use eglur_source::{ByteOffset, FileId, SourceFile};
    use eglur_syntax::{FrontendOutcome, parse};

    #[test]
    fn exits_cannot_skip_a_nearer_recipient() {
        let source = SourceFile::new(
            FileId::new(0),
            format!("fn f() -> Unit = ({}())", "(),".repeat(130)).into_bytes(),
        );
        let FrontendOutcome::Parsed(parsed) = parse(&source) else {
            panic!("fixture must parse")
        };
        let hir = eglur_hir::lower(&parsed);
        let (_, body) = hir.bodies().next().unwrap();
        let module = ModuleId::from_index(0).unwrap();
        let mut keys = body
            .expressions()
            .map(|(id, _)| ExpressionKey::new(module, id));
        let outer = ControlRegionKey::Checked(keys.next().unwrap());
        let inner = ControlRegionKey::Checked(keys.next().unwrap());
        let question = ControlTransferKind::QuestionShortCircuit;
        let fault = ControlTransferKind::CheckedFault(NumericFaultCause::Overflow);
        let mut state = FlowState::default();
        let mut frames = Collectors::default();
        assert!(frames.recipient(fault, &outer).is_err());
        frames.enter(outer.clone(), &state);
        for key in keys.take(128) {
            let top = ControlRegionKey::Result(key);
            frames.enter(top.clone(), &state);
            assert!(frames.recipient(question, &top).is_ok());
            assert!(frames.recipient(fault, &outer).is_ok());
            frames.enter(inner.clone(), &state);
            assert!(frames.recipient(question, &top).is_err());
            assert!(frames.recipient(fault, &outer).is_err());
            assert!(frames.recipient(fault, &inner).is_ok());
            frames.finish(&mut state, &mut ExpressionFlow::default());
            assert!(frames.recipient(fault, &outer).is_ok());
        }
    }

    #[test]
    fn only_live_inputs_can_lose_state_and_joins_keep_the_earliest_cause() {
        let source = SourceFile::new(FileId::new(0), b"fn f() -> Unit = ()".to_vec());
        let FrontendOutcome::Parsed(parsed) = parse(&source) else {
            panic!("fixture must parse")
        };
        let hir = eglur_hir::lower(&parsed);
        let (_, body) = hir.bodies().next().unwrap();
        let origin = body.expressions().next().unwrap().1.origin();
        let first = Witness {
            start: ByteOffset::new(1),
            origin,
        };
        let last = Witness {
            start: ByteOffset::new(2),
            origin,
        };
        let loss = Handoff::Withheld(first);
        assert_eq!(Route::Absent.requiring(loss), Route::Absent);
        assert_eq!(Route::Present.requiring(loss), Route::Blocked(first));
        assert_eq!(Route::Blocked(last).requiring(loss), Route::Blocked(last));
        let routes = [
            Route::Absent,
            Route::Present,
            Route::Blocked(first),
            Route::Blocked(last),
        ];
        for a in routes {
            assert_eq!(a.join(Route::Absent), a);
            assert_eq!(a.join(Route::Blocked(first)), Route::Blocked(first));
            for b in routes {
                assert_eq!(a.join(b), b.join(a));
                for c in routes {
                    assert_eq!(a.join(b).join(c), a.join(b.join(c)));
                }
            }
        }
    }
}
