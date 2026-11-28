//! Data-race detection. Spec §9 (races.v@4b96b6d).
//!
//! Before each scheduling step the interpreter computes every thread's next
//! memory access (`next_access_thread`) and checks the pool against
//! `nonracing_threadpool`. By `safe_nonracing` (races.v:187-190@4b96b6d), a
//! reachable racing configuration means the program is not safe: some
//! schedule from it reaches a stuck thread. So reporting the race as UB is
//! sound w.r.t. spec §7, and it catches races that the random schedule
//! happened not to turn into a stuck step.

use super::heap::Heap;
use super::step::lit_compare;
use crate::core::syntax::*;

/// Spec: `access_kind` (races.v:6@4b96b6d).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AccessKind {
    Read,
    Write,
    Free,
}

/// An access of `kind` with `order` to the cells `block`, offsets
/// `lo..hi`. A `Read`/`Write`/`CAS` touches one cell; a `Free` touches
/// `n` cells (`Access_free`, races.v:24-27@4b96b6d).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Access {
    pub kind: AccessKind,
    pub order: Order,
    pub block: Block,
    pub lo: i64,
    pub hi: i64,
}

impl Access {
    fn one(kind: AccessKind, order: Order, l: Loc) -> Access {
        Access {
            kind,
            order,
            block: l.block,
            lo: l.offset,
            hi: l.offset.saturating_add(1),
        }
    }

    /// The first location both accesses touch, if any.
    pub fn overlap(&self, other: &Access) -> Option<Loc> {
        if self.block != other.block {
            return None;
        }
        let lo = self.lo.max(other.lo);
        (lo < self.hi.min(other.hi)).then_some(Loc {
            block: self.block,
            offset: lo,
        })
    }

    pub fn describe(&self) -> String {
        let o = match self.order {
            Order::Sc => "atomic",
            Order::Na1 | Order::Na2 => "non-atomic",
        };
        let k = match self.kind {
            AccessKind::Read => "read",
            AccessKind::Write => "write",
            AccessKind::Free => "free",
        };
        format!("{o} {k}")
    }
}

/// Spec: `nonracing_accesses` (races.v:62-67@4b96b6d).
///
/// ```coq
/// | (_, ScOrd), (_, ScOrd) => True
/// | (ReadAcc, _), (ReadAcc, _) => True
/// | _, _ => False
/// ```
pub fn nonracing(a1: &Access, a2: &Access) -> bool {
    (a1.order == Order::Sc && a2.order == Order::Sc)
        || (a1.kind == AccessKind::Read && a2.kind == AccessKind::Read)
}

/// The head redex of `e`: the subterm a step of `e` would apply a head rule
/// to, following the evaluation contexts of `step::step` (spec §4).
/// `None` if `e` is a value.
fn head_redex(e: &E) -> Option<&E> {
    if e.is_val() {
        return None;
    }
    let next: Option<&E> = match &**e {
        Expr::BinOp(_, a, b) | Expr::Write(_, a, b) | Expr::Free(a, b) => {
            [a, b].into_iter().find(|x| !x.is_val())
        }
        Expr::Cas(a, b, c) => [a, b, c].into_iter().find(|x| !x.is_val()),
        Expr::App(f, args) => std::iter::once(f).chain(args).find(|x| !x.is_val()),
        Expr::Read(_, a) | Expr::Alloc(a) | Expr::Case(a, _) => (!a.is_val()).then_some(a),
        Expr::Fork(_) | Expr::Var(_) => None,
        Expr::Lit(_) | Expr::Rec(..) | Expr::Intrinsic(_) => unreachable!(),
    };
    match next {
        Some(sub) => head_redex(sub),
        None => Some(e),
    }
}

/// Spec: `next_access_thread` (races.v:53-55@4b96b6d) via
/// `next_access_head` (races.v:10-27@4b96b6d). A CAS may have two possible
/// next accesses; bapak's `lit_compare` is deterministic, so it has one.
pub fn next_access(e: &E, heap: &Heap) -> Option<Access> {
    let r = head_redex(e)?;
    let lit = |x: &E| match &**x {
        Expr::Lit(l) => Some(*l),
        _ => None,
    };
    match &**r {
        // Access_read
        Expr::Read(o, a) => match lit(a)? {
            BaseLit::Loc(l) => Some(Access::one(AccessKind::Read, *o, l)),
            _ => None,
        },
        // Access_write: `is_Some (to_val e)`
        Expr::Write(o, a, v) if v.is_val() => match lit(a)? {
            BaseLit::Loc(l) => Some(Access::one(AccessKind::Write, *o, l)),
            _ => None,
        },
        // Access_cas_fail / Access_cas_suc
        Expr::Cas(a, e1, e2) => {
            let (BaseLit::Loc(l), lit1, _lit2) = (lit(a)?, lit(e1)?, lit(e2)?) else {
                return None;
            };
            let (_, cur) = heap.get(l)?;
            let litl = lit(cur)?;
            let kind = if lit_compare(lit1, litl)? {
                AccessKind::Write
            } else {
                AccessKind::Read
            };
            Some(Access::one(kind, Order::Sc, l))
        }
        // Access_free: `0 ≤ i < n`, order Na2Ord.
        Expr::Free(a, b) => match (lit(a)?, lit(b)?) {
            (BaseLit::Int(n), BaseLit::Loc(l)) if n > 0 => Some(Access {
                kind: AccessKind::Free,
                order: Order::Na2,
                block: l.block,
                lo: l.offset,
                hi: l.offset.saturating_add(n),
            }),
            _ => None,
        },
        _ => None,
    }
}

/// A violation of `nonracing_threadpool` (races.v:69-71@4b96b6d).
pub struct Race {
    pub t1: usize,
    pub a1: Access,
    pub t2: usize,
    pub a2: Access,
    pub loc: Loc,
}

/// Spec: `nonracing_threadpool el σ`. Returns the first racing pair.
pub fn find_race(threads: &[E], heap: &Heap) -> Option<Race> {
    let accs: Vec<(usize, Access)> = threads
        .iter()
        .enumerate()
        .filter_map(|(i, e)| next_access(e, heap).map(|a| (i, a)))
        .collect();
    for (x, (t1, a1)) in accs.iter().enumerate() {
        for (t2, a2) in &accs[x + 1..] {
            if let Some(loc) = a1.overlap(a2)
                && !nonracing(a1, a2)
            {
                return Some(Race {
                    t1: *t1,
                    a1: *a1,
                    t2: *t2,
                    a2: *a2,
                    loc,
                });
            }
        }
    }
    None
}

#[cfg(test)]
mod tests {
    use super::*;

    fn acc(kind: AccessKind, order: Order) -> Access {
        Access {
            kind,
            order,
            block: 1,
            lo: 0,
            hi: 1,
        }
    }

    /// The table in spec §9.2.
    #[test]
    fn race_table() {
        use AccessKind::*;
        let all = [
            ("SC read", acc(Read, Order::Sc)),
            ("SC write", acc(Write, Order::Sc)),
            ("Na read", acc(Read, Order::Na1)),
            ("Na write", acc(Write, Order::Na1)),
            ("free", acc(Free, Order::Na2)),
        ];
        let expected = [
            [true, true, true, false, false],
            [true, true, false, false, false],
            [true, false, true, false, false],
            [false, false, false, false, false],
            [false, false, false, false, false],
        ];
        for (i, (n1, a1)) in all.iter().enumerate() {
            for (j, (n2, a2)) in all.iter().enumerate() {
                assert_eq!(nonracing(a1, a2), expected[i][j], "{n1} vs {n2}");
            }
        }
    }
}
