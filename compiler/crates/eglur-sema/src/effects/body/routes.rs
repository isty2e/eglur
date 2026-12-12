use std::rc::Rc;

use crate::body_types::MatchTest;

/// The innermost match is the outermost layer of each map. Within a
/// layer, a higher bit splits a wider interval of the typed partition.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub(super) struct Split {
    pub(super) layer: usize,
    bit: u32,
}

#[derive(Clone, Default)]
pub(super) enum Routes {
    None,
    #[default]
    All,
    Split(Rc<(Split, [Self; 2])>),
}

impl Routes {
    pub(super) fn same(&self, other: &Self) -> bool {
        match (self, other) {
            (Self::All, Self::All) | (Self::None, Self::None) => true,
            (Self::Split(a), Self::Split(b)) => Rc::ptr_eq(a, b),
            _ => false,
        }
    }

    pub(super) fn key(&self) -> Option<Split> {
        match self {
            Self::Split(node) => Some(node.0),
            _ => None,
        }
    }

    pub(super) fn halves(&self, key: Split) -> [&Self; 2] {
        match self {
            Self::Split(node) if node.0 == key => node.1.each_ref(),
            _ => [self, self],
        }
    }

    fn branch(key: Split, left: Self, right: Self) -> Self {
        if left.same(&right) {
            left
        } else {
            Self::Split(Rc::new((key, [left, right])))
        }
    }

    pub(super) fn interval(layer: usize, width: usize, test: MatchTest) -> Self {
        fn build(layer: usize, test: MatchTest, start: usize, end: usize) -> Routes {
            if test.end <= start || end <= test.start {
                return Routes::None;
            }
            if test.start <= start && end <= test.end {
                return Routes::All;
            }
            let mid = start + (end - start) / 2;
            Routes::branch(
                Split {
                    layer,
                    bit: (end - start).ilog2(),
                },
                build(layer, test, start, mid),
                build(layer, test, mid, end),
            )
        }
        build(layer, test, 0, width)
    }

    pub(super) fn union(&self, other: &Self) -> Self {
        if self.same(other) {
            return self.clone();
        }
        match (self, other) {
            (Self::All, _) | (_, Self::All) => Self::All,
            (Self::None, _) => other.clone(),
            (_, Self::None) => self.clone(),
            (Self::Split(a), Self::Split(b)) => {
                let key = a.0.max(b.0);
                let [l, r] = self.halves(key);
                let [x, y] = other.halves(key);
                Self::branch(key, l.union(x), r.union(y))
            }
        }
    }

    /// Split a live region into matched and missed inputs without scanning
    /// preceding holes when a catch-all or a whole constructor is tested.
    pub(super) fn partition(&self, test: &Self) -> (Self, Self) {
        match (self, test) {
            (Self::None, _) => (Self::None, Self::None),
            (_, Self::None) => (Self::None, self.clone()),
            (_, Self::All) => (self.clone(), Self::None),
            (_, Self::Split(node)) => {
                let key = self.key().map_or(node.0, |k| k.max(node.0));
                let [l, r] = self.halves(key);
                let [x, y] = test.halves(key);
                let (a, b) = l.partition(x);
                let (c, d) = r.partition(y);
                (Self::branch(key, a, c), Self::branch(key, b, d))
            }
        }
    }
}
