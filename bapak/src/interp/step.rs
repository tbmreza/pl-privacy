//! One step of one thread: evaluation contexts (spec §4) and `head_step`
//! (spec §6). Every rule names the spec rule it implements.
//!
//! A thread with no step is **stuck**, which is undefined behaviour
//! (spec §7). `Stuck` carries a classification (`UbKind`) for the report.
//! The classification only explains the failure: whether a step exists is
//! decided by the spec rules alone.

use std::rc::Rc;

use super::heap::{Heap, LockState, Missing};
use super::{Host, TrapKind, UbKind};
use crate::core::print::print_expr;
use crate::core::subst::subst_l;
use crate::core::syntax::*;

pub enum Step {
    /// The thread steps to this expression.
    Next(E),
    /// No rule applies: undefined behaviour.
    Stuck(UbKind, String),
    /// D1 trap or `__abort` (deviations D1, D3).
    Trap(TrapKind, String),
    /// `__exit n` (deviation D3).
    Exit(i64),
}

impl Step {
    fn map(self, f: impl FnOnce(E) -> Expr) -> Step {
        match self {
            Step::Next(e) => Step::Next(Rc::new(f(e))),
            other => other,
        }
    }
}

/// Per-step context: the heap, newly forked threads, and the host (D3).
pub struct Ctx<'a> {
    pub heap: &'a mut Heap,
    pub forked: &'a mut Vec<E>,
    pub host: &'a mut Host,
}

fn stuck(kind: UbKind, msg: impl Into<String>) -> Step {
    Step::Stuck(kind, msg.into())
}

fn show(e: &Expr) -> String {
    let s = print_expr(e);
    if s.chars().count() > 60 {
        let t: String = s.chars().take(57).collect();
        format!("{t}...")
    } else {
        s
    }
}

/// `e` must not be a value.
///
/// Evaluation contexts are spec `ectx_item` / `fill_item`
/// (lang.v:93-125@4b96b6d): left to right, call by value. The first
/// non-value subterm in context position is stepped; if there is none, a
/// head rule applies.
pub fn step(cx: &mut Ctx, e: &E) -> Step {
    match &**e {
        Expr::Lit(_) | Expr::Rec(..) | Expr::Intrinsic(_) => {
            unreachable!("step called on a value")
        }
        // Not a value and no context or rule applies (programs are closed
        // after linking, so this does not happen in practice).
        Expr::Var(x) => stuck(UbKind::Stuck, format!("unbound variable \"{x}\"")),
        Expr::BinOp(op, a, b) => {
            // spec: BinOpLCtx, BinOpRCtx (lang.v:94-95@4b96b6d)
            if !a.is_val() {
                return step(cx, a).map(|a| Expr::BinOp(*op, a, b.clone()));
            }
            if !b.is_val() {
                return step(cx, b).map(|b| Expr::BinOp(*op, a.clone(), b));
            }
            head_binop(cx.heap, *op, a, b)
        }
        Expr::App(f, args) => {
            // spec: AppLCtx (lang.v:96@4b96b6d)
            if !f.is_val() {
                return step(cx, f).map(|f| Expr::App(f, args.clone()));
            }
            // spec: AppRCtx (lang.v:97@4b96b6d): arguments left to right.
            if let Some(i) = args.iter().position(|a| !a.is_val()) {
                return step(cx, &args[i]).map(|a| {
                    let mut args = args.clone();
                    args[i] = a;
                    Expr::App(f.clone(), args)
                });
            }
            head_app(cx, f, args)
        }
        Expr::Read(o, a) => {
            // spec: ReadCtx (lang.v:98@4b96b6d)
            if !a.is_val() {
                return step(cx, a).map(|a| Expr::Read(*o, a));
            }
            head_read(cx.heap, *o, a)
        }
        Expr::Write(o, a, b) => {
            // spec: WriteLCtx, WriteRCtx (lang.v:99-100@4b96b6d)
            if !a.is_val() {
                return step(cx, a).map(|a| Expr::Write(*o, a, b.clone()));
            }
            if !b.is_val() {
                return step(cx, b).map(|b| Expr::Write(*o, a.clone(), b));
            }
            head_write(cx.heap, *o, a, b)
        }
        Expr::Cas(a, b, c) => {
            // spec: CasLCtx, CasMCtx, CasRCtx (lang.v:101-103@4b96b6d)
            if !a.is_val() {
                return step(cx, a).map(|a| Expr::Cas(a, b.clone(), c.clone()));
            }
            if !b.is_val() {
                return step(cx, b).map(|b| Expr::Cas(a.clone(), b, c.clone()));
            }
            if !c.is_val() {
                return step(cx, c).map(|c| Expr::Cas(a.clone(), b.clone(), c));
            }
            head_cas(cx.heap, a, b, c)
        }
        Expr::Alloc(a) => {
            // spec: AllocCtx (lang.v:104@4b96b6d)
            if !a.is_val() {
                return step(cx, a).map(Expr::Alloc);
            }
            head_alloc(cx.heap, a)
        }
        Expr::Free(a, b) => {
            // spec: FreeLCtx, FreeRCtx (lang.v:105-106@4b96b6d)
            if !a.is_val() {
                return step(cx, a).map(|a| Expr::Free(a, b.clone()));
            }
            if !b.is_val() {
                return step(cx, b).map(|b| Expr::Free(a.clone(), b));
            }
            head_free(cx.heap, a, b)
        }
        Expr::Case(a, el) => {
            // spec: CaseCtx (lang.v:107@4b96b6d): only the scrutinee.
            if !a.is_val() {
                return step(cx, a).map(|a| Expr::Case(a, el.clone()));
            }
            head_case(a, el)
        }
        // spec: ForkS (lang.v:336-337@4b96b6d). No context: the forked
        // expression is not evaluated by this thread.
        Expr::Fork(a) => {
            cx.forked.push(a.clone());
            Step::Next(Expr::poison())
        }
    }
}

fn as_lit(e: &Expr) -> Option<BaseLit> {
    match e {
        Expr::Lit(l) => Some(*l),
        _ => None,
    }
}

/// Spec: `lit_eq σ` / `lit_neq` (lang.v:194-220@4b96b6d), as a function.
///
/// Returns `Some(true)` for a `lit_eq` derivation, `Some(false)` for a
/// `lit_neq` one, `None` when neither exists (the comparison is stuck).
///
/// The spec is non-deterministic when a location is unallocated
/// (`LocUnallocL`/`LocUnallocR`): two different locations may then also be
/// `lit_eq`. bapak always takes the structural answer, which is one of the
/// allowed outcomes (`LocRefl` or `LocNeq` always applies). This refines the
/// spec; it never reports a result the spec forbids. (ADR-19.)
pub fn lit_compare(l1: BaseLit, l2: BaseLit) -> Option<bool> {
    use BaseLit::*;
    match (l1, l2) {
        // IntRefl / IntNeq
        (Int(a), Int(b)) => Some(a == b),
        // LocRefl / LocNeq (and LocUnallocL/R, see above)
        (Loc(a), Loc(b)) => Some(a == b),
        // LocNeqNullR / LocNeqNullL
        (Loc(_), Int(0)) | (Int(0), Loc(_)) => Some(false),
        // "No refl case for poison"; a location and a non-zero integer are
        // unrelated.
        _ => None,
    }
}

fn poison_or(l: &[BaseLit], msg: String) -> Step {
    if l.contains(&BaseLit::Poison) {
        // Spec comment lang.v:169-170@4b96b6d: poison is stuck when used for
        // anything but a memory read or write.
        stuck(UbKind::Poison, format!("{msg} (operand is poison)"))
    } else {
        stuck(UbKind::Stuck, msg)
    }
}

/// Spec: `BinOpS` (lang.v:239-241@4b96b6d) with `bin_op_eval`
/// (lang.v:222-234@4b96b6d).
fn head_binop(_heap: &Heap, op: BinOp, a: &E, b: &E) -> Step {
    use BaseLit::*;
    let (Some(l1), Some(l2)) = (as_lit(a), as_lit(b)) else {
        return stuck(
            UbKind::Stuck,
            format!(
                "{op:?} applied to a function: {}",
                show(&Expr::BinOp(op, a.clone(), b.clone()))
            ),
        );
    };
    let overflow =
        |what: &str| Step::Trap(TrapKind::Overflow, format!("integer overflow in {what}"));
    match (op, l1, l2) {
        // BinOpPlus. Deviation D1: ℤ is i64 and overflow traps.
        (BinOp::Plus, Int(x), Int(y)) => match x.checked_add(y) {
            Some(z) => Step::Next(Expr::int(z)),
            None => overflow(&format!("{x} + {y}")),
        },
        // BinOpMinus. Deviation D1.
        (BinOp::Minus, Int(x), Int(y)) => match x.checked_sub(y) {
            Some(z) => Step::Next(Expr::int(z)),
            None => overflow(&format!("{x} - {y}")),
        },
        // BinOpLe
        (BinOp::Le, Int(x), Int(y)) => Step::Next(Expr::lit(lit_of_bool(x <= y))),
        // BinOpEqTrue / BinOpEqFalse
        (BinOp::Eq, l1, l2) => match lit_compare(l1, l2) {
            Some(b) => Step::Next(Expr::lit(lit_of_bool(b))),
            None => poison_or(
                &[l1, l2],
                format!(
                    "`=` has no lit_eq/lit_neq derivation: {}",
                    show(&Expr::BinOp(op, a.clone(), b.clone()))
                ),
            ),
        },
        // BinOpOffset, via shift_loc (lang.v:177@4b96b6d). Deviation D1 for
        // the offset arithmetic.
        (BinOp::Offset, Loc(l), Int(z)) => match l.offset.checked_add(z) {
            Some(o) => Step::Next(Expr::lit(Loc(crate::core::syntax::Loc {
                block: l.block,
                offset: o,
            }))),
            None => overflow("pointer offset"),
        },
        _ => poison_or(
            &[l1, l2],
            format!(
                "no bin_op_eval rule for {}",
                show(&Expr::BinOp(op, a.clone(), b.clone()))
            ),
        ),
    }
}

/// Spec: `BetaS` (lang.v:242-246@4b96b6d), and the intrinsics (D3).
fn head_app(cx: &mut Ctx, f: &E, args: &[E]) -> Step {
    match &**f {
        Expr::Rec(fb, xl, body) => {
            // `subst_l (f::xl) (Rec f xl e :: el) e = Some e'`
            let mut bs = Vec::with_capacity(xl.len() + 1);
            bs.push(fb.clone());
            bs.extend(xl.iter().cloned());
            let mut vs = Vec::with_capacity(args.len() + 1);
            vs.push(f.clone());
            vs.extend(args.iter().cloned());
            match subst_l(&bs, &vs, body) {
                Some(e) => Step::Next(e),
                None => stuck(
                    UbKind::Stuck,
                    format!(
                        "function takes {} argument(s) but was given {}",
                        xl.len(),
                        args.len()
                    ),
                ),
            }
        }
        Expr::Intrinsic(i) => cx.host.call(*i, args),
        Expr::Lit(l) => poison_or(
            &[*l],
            format!(
                "calling a non-function: {}",
                show(&Expr::App(f.clone(), args.to_vec()))
            ),
        ),
        _ => unreachable!("callee is a value"),
    }
}

/// Explains why `σ !! l = None`.
fn missing(heap: &Heap, l: crate::core::syntax::Loc, what: &str) -> Step {
    match heap.missing(l) {
        Missing::Freed => stuck(
            UbKind::UseAfterFree,
            format!("{what} location {l}, whose block has been freed"),
        ),
        Missing::OutOfBounds { size } => stuck(
            UbKind::OutOfBounds,
            format!("{what} location {l}, outside its block of {size} cell(s)"),
        ),
        Missing::NeverAllocated => stuck(
            UbKind::OutOfBounds,
            format!("{what} location {l}, which was never allocated"),
        ),
    }
}

fn not_a_loc(l: Option<BaseLit>, what: &str) -> Step {
    match l {
        Some(BaseLit::Poison) => stuck(UbKind::Poison, format!("{what} through a poison pointer")),
        Some(l) => stuck(
            UbKind::Stuck,
            format!("{what} through a non-location {}", show(&Expr::Lit(l))),
        ),
        None => stuck(UbKind::Stuck, format!("{what} through a function value")),
    }
}

/// Spec: `ReadScS`, `ReadNa1S`, `ReadNa2S` (lang.v:247-261@4b96b6d).
fn head_read(heap: &mut Heap, o: Order, a: &E) -> Step {
    let Some(BaseLit::Loc(l)) = as_lit(a) else {
        return not_a_loc(as_lit(a), "read");
    };
    let Some((st, v)) = heap.get(l).cloned() else {
        return missing(heap, l, "read of");
    };
    match (o, st) {
        // ReadScS: `σ !! l = Some (RSt n, v)` → `of_val v`, σ unchanged.
        (Order::Sc, LockState::R(_)) => Step::Next(v),
        // ReadNa1S: → `Read Na2Ord l`, `<[l:=(RSt (S n), v)]>σ`.
        (Order::Na1, LockState::R(n)) => {
            heap.set_lock(l, LockState::R(n + 1));
            Step::Next(Rc::new(Expr::Read(Order::Na2, a.clone())))
        }
        // ReadNa2S: `σ !! l = Some (RSt (S n), v)` → `of_val v`,
        // `<[l:=(RSt n, v)]>σ`.
        (Order::Na2, LockState::R(n)) if n > 0 => {
            heap.set_lock(l, LockState::R(n - 1));
            Step::Next(v)
        }
        (_, LockState::W) => stuck(
            UbKind::DataRace,
            format!("read of {l} while a non-atomic write to it is in progress"),
        ),
        (Order::Na2, LockState::R(_)) => stuck(
            UbKind::DataRace,
            format!("completing a non-atomic read of {l} whose read count is 0"),
        ),
    }
}

/// Spec: `WriteScS`, `WriteNa1S`, `WriteNa2S` (lang.v:262-282@4b96b6d).
fn head_write(heap: &mut Heap, o: Order, a: &E, v: &E) -> Step {
    let Some(BaseLit::Loc(l)) = as_lit(a) else {
        return not_a_loc(as_lit(a), "write");
    };
    let Some((st, old)) = heap.get(l).cloned() else {
        return missing(heap, l, "write to");
    };
    match (o, st) {
        // WriteScS: needs `RSt 0`; → `☠`, `<[l:=(RSt 0, v)]>σ`.
        (Order::Sc, LockState::R(0)) => {
            heap.set(l, LockState::R(0), v.clone());
            Step::Next(Expr::poison())
        }
        // WriteNa1S: needs `RSt 0`; → `Write Na2Ord l e`, `<[l:=(WSt, v')]>σ`.
        (Order::Na1, LockState::R(0)) => {
            heap.set(l, LockState::W, old);
            Step::Next(Rc::new(Expr::Write(Order::Na2, a.clone(), v.clone())))
        }
        // WriteNa2S: needs `WSt`; → `☠`, `<[l:=(RSt 0, v)]>σ`.
        (Order::Na2, LockState::W) => {
            heap.set(l, LockState::R(0), v.clone());
            Step::Next(Expr::poison())
        }
        (_, LockState::R(n)) if n > 0 => stuck(
            UbKind::DataRace,
            format!("write to {l} while {n} non-atomic read(s) of it are in progress"),
        ),
        (_, LockState::W) => stuck(
            UbKind::DataRace,
            format!("write to {l} while a non-atomic write to it is in progress"),
        ),
        (_, LockState::R(_)) => stuck(
            UbKind::DataRace,
            format!("completing a non-atomic write to {l} that was not started"),
        ),
    }
}

/// Spec: `CasFailS`, `CasSucS`, `CasStuckS` (lang.v:283-317@4b96b6d).
fn head_cas(heap: &mut Heap, a: &E, e1: &E, e2: &E) -> Step {
    let Some(BaseLit::Loc(l)) = as_lit(a) else {
        return not_a_loc(as_lit(a), "CAS");
    };
    // `to_val e1 = Some (LitV lit1)`, `to_val e2 = Some (LitV lit2)`
    let (Some(lit1), Some(lit2)) = (as_lit(e1), as_lit(e2)) else {
        return stuck(UbKind::Stuck, "CAS with a function value as an operand");
    };
    let Some((st, cur)) = heap.get(l).cloned() else {
        return missing(heap, l, "CAS on");
    };
    // `σ !! l = Some (_, LitV litl)`
    let Some(litl) = as_lit(&cur) else {
        return stuck(UbKind::Stuck, format!("CAS on {l}, which holds a function"));
    };
    let LockState::R(n) = st else {
        return stuck(
            UbKind::DataRace,
            format!("CAS on {l} while a non-atomic write to it is in progress"),
        );
    };
    match lit_compare(lit1, litl) {
        // CasFailS: `lit_neq lit1 litl`, any `RSt n`.
        Some(false) => Step::Next(Expr::lit(lit_of_bool(false))),
        // CasSucS: `lit_eq σ lit1 litl`, `RSt 0`.
        Some(true) if n == 0 => {
            heap.set(l, LockState::R(0), Rc::new(Expr::Lit(lit2)));
            Step::Next(Expr::lit(lit_of_bool(true)))
        }
        // CasStuckS: `lit_eq σ lit1 litl`, `0 < n` → `stuck_term`.
        Some(true) => stuck(
            UbKind::DataRace,
            format!("successful CAS on {l} while {n} non-atomic read(s) of it are in progress"),
        ),
        None => poison_or(
            &[lit1, litl],
            format!(
                "CAS compares {} with {}, which have no lit_eq/lit_neq derivation",
                show(&Expr::Lit(lit1)),
                show(&Expr::Lit(litl))
            ),
        ),
    }
}

/// Largest allocation the interpreter performs (a resource limit, not a
/// semantic rule).
pub const MAX_ALLOC: i64 = 1 << 24;

/// Spec: `AllocS` (lang.v:318-324@4b96b6d).
fn head_alloc(heap: &mut Heap, a: &E) -> Step {
    match as_lit(a) {
        // `0 < n` → `Lit (LitLoc l)`, `init_mem l (Z.to_nat n) σ`
        Some(BaseLit::Int(n)) if n > 0 => {
            if n > MAX_ALLOC {
                return Step::Trap(
                    TrapKind::Limit,
                    format!("Alloc {n} exceeds the interpreter's limit of {MAX_ALLOC} cells"),
                );
            }
            let l = heap.fresh_block();
            heap.init_mem(l, n);
            Step::Next(Expr::lit(BaseLit::Loc(l)))
        }
        Some(BaseLit::Int(n)) => stuck(
            UbKind::Stuck,
            format!("Alloc {n}: the size must be positive"),
        ),
        l => poison_or(
            &l.into_iter().collect::<Vec<_>>(),
            "Alloc of a non-integer size".into(),
        ),
    }
}

/// Spec: `FreeS` (lang.v:325-331@4b96b6d).
fn head_free(heap: &mut Heap, a: &E, b: &E) -> Step {
    let (n, l) = match (as_lit(a), as_lit(b)) {
        (Some(BaseLit::Int(n)), Some(BaseLit::Loc(l))) => (n, l),
        (Some(BaseLit::Poison), _) | (_, Some(BaseLit::Poison)) => {
            return stuck(UbKind::Poison, "Free with a poison operand");
        }
        (_, Some(BaseLit::Loc(_))) => {
            return stuck(UbKind::BadFree, "Free with a non-integer size");
        }
        (_, other) => {
            return stuck(
                UbKind::BadFree,
                format!(
                    "Free of a non-location {}",
                    other.map_or("function".to_string(), |l| show(&Expr::Lit(l)))
                ),
            );
        }
    };
    if n <= 0 {
        return stuck(
            UbKind::BadFree,
            format!("Free {n}: the size must be positive"),
        );
    }
    // `∀ m, is_Some (σ !! (l +ₗ m)) ↔ 0 ≤ m < n`
    if heap.is_exact_block(l, n) {
        heap.free_mem(l, n);
        return Step::Next(Expr::poison());
    }
    let why = match heap.blocks.get(&l.block) {
        Some(info) if info.freed => format!("block of {l} is already freed"),
        Some(info) if l.offset != 0 => {
            format!("{l} is not the start of its block of {} cell(s)", info.size)
        }
        Some(info) => format!("size {n} does not match its block of {} cell(s)", info.size),
        None => format!("{l} was never allocated"),
    };
    stuck(UbKind::BadFree, format!("Free {n} {l}: {why}"))
}

/// Spec: `CaseS` (lang.v:332-335@4b96b6d).
fn head_case(a: &E, el: &[E]) -> Step {
    match as_lit(a) {
        // `0 ≤ i`, `el !! (Z.to_nat i) = Some e`
        Some(BaseLit::Int(i)) if i >= 0 && (i as u64) < el.len() as u64 => {
            Step::Next(el[i as usize].clone())
        }
        Some(BaseLit::Int(i)) => stuck(
            UbKind::Stuck,
            format!("case on {i}, but there are {} branch(es)", el.len()),
        ),
        Some(BaseLit::Poison) => stuck(UbKind::Poison, "case/if on poison"),
        Some(l) => stuck(
            UbKind::Stuck,
            format!("case/if on a location {}", show(&Expr::Lit(l))),
        ),
        None => stuck(UbKind::Stuck, "case/if on a function value"),
    }
}
