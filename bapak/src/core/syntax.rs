//! Core λRust syntax, one constructor per constructor of the spec.
//!
//! Spec: `docs/lambda-rust-spec.md` §1 (lang.v:9-85@4b96b6d). The only
//! additions are listed as deviations in ADR §4:
//! - `Int` holds an `i64`, not ℤ (D1).
//! - `Expr::Intrinsic` names a host primitive (D3, ADR-10).

use std::fmt;
use std::rc::Rc;

/// A shared, immutable expression. Substitution and evaluation build new
/// trees that share unchanged subtrees.
pub type E = Rc<Expr>;

/// Block identifier. Spec: `block : Set := positive` (lang.v:9@4b96b6d), so
/// valid blocks are `>= 1`.
pub type Block = u64;

/// Spec: `loc : Set := block * Z` (lang.v:10@4b96b6d).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Loc {
    pub block: Block,
    pub offset: i64,
}

/// Spec: `base_lit` (lang.v:17-18@4b96b6d).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum BaseLit {
    /// `LitPoison`, written `☠`.
    Poison,
    /// `LitLoc l`.
    Loc(Loc),
    /// `LitInt n`. D1: 64-bit, overflow traps.
    Int(i64),
}

/// Spec: `bin_op` (lang.v:19-20@4b96b6d).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum BinOp {
    Plus,
    Minus,
    Le,
    Eq,
    Offset,
}

/// Spec: `order` (lang.v:21-22@4b96b6d).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Order {
    Sc,
    Na1,
    Na2,
}

/// stdpp `binder`: `BAnon` (`<>`) or `BNamed x`.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Binder {
    Anon,
    Named(Rc<str>),
}

impl Binder {
    pub fn named(s: &str) -> Binder {
        Binder::Named(Rc::from(s))
    }

    pub fn name(&self) -> Option<&str> {
        match self {
            Binder::Anon => None,
            Binder::Named(s) => Some(s),
        }
    }
}

/// Host primitives (ADR-10). Not part of λRust: deviation D3.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Intrinsic {
    ReadByte,
    WriteByte,
    Exit,
    Abort,
}

impl Intrinsic {
    pub const ALL: [Intrinsic; 4] = [
        Intrinsic::ReadByte,
        Intrinsic::WriteByte,
        Intrinsic::Exit,
        Intrinsic::Abort,
    ];

    pub fn name(self) -> &'static str {
        match self {
            Intrinsic::ReadByte => "__read_byte",
            Intrinsic::WriteByte => "__write_byte",
            Intrinsic::Exit => "__exit",
            Intrinsic::Abort => "__abort",
        }
    }

    pub fn from_name(s: &str) -> Option<Intrinsic> {
        Intrinsic::ALL.into_iter().find(|i| i.name() == s)
    }

    /// Number of arguments (ADR-10 signatures).
    pub fn arity(self) -> usize {
        match self {
            Intrinsic::ReadByte | Intrinsic::Abort => 0,
            Intrinsic::WriteByte | Intrinsic::Exit => 1,
        }
    }
}

/// Spec: `expr` (lang.v:32-44@4b96b6d), plus `Intrinsic` (D3).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Expr {
    Var(Rc<str>),
    Lit(BaseLit),
    Rec(Binder, Vec<Binder>, E),
    BinOp(BinOp, E, E),
    App(E, Vec<E>),
    Read(Order, E),
    Write(Order, E, E),
    Cas(E, E, E),
    Alloc(E),
    Free(E, E),
    Case(E, Vec<E>),
    Fork(E),
    Intrinsic(Intrinsic),
}

impl Expr {
    /// Spec `to_val` (lang.v:79-85@4b96b6d), for closed programs.
    ///
    /// The spec only treats `Rec f xl e` as a value when `e` is closed under
    /// `f :: xl`. bapak checks closedness once when a program is loaded
    /// (`program::link`). Substitution of closed values preserves closedness
    /// (`subst_is_closed`, lang.v:511-512@4b96b6d), so during evaluation
    /// every `Rec` is closed and this function need not re-check.
    /// `Intrinsic` values are deviation D3.
    pub fn is_val(&self) -> bool {
        matches!(self, Expr::Lit(_) | Expr::Rec(..) | Expr::Intrinsic(_))
    }

    pub fn lit(l: BaseLit) -> E {
        Rc::new(Expr::Lit(l))
    }

    pub fn int(n: i64) -> E {
        Expr::lit(BaseLit::Int(n))
    }

    pub fn poison() -> E {
        Expr::lit(BaseLit::Poison)
    }

    pub fn var(s: &str) -> E {
        Rc::new(Expr::Var(Rc::from(s)))
    }
}

// ---------------------------------------------------------------------------
// Derived forms. Spec §8 (lang.v:636-647@4b96b6d) and notation.v.

/// `Lam xl e := Rec BAnon xl e` (lang.v:637@4b96b6d).
pub fn lam(xl: Vec<Binder>, e: E) -> E {
    Rc::new(Expr::Rec(Binder::Anon, xl, e))
}

/// `Let x e1 e2 := App (Lam [x] e2) [e1]` (lang.v:638@4b96b6d).
pub fn let_(x: Binder, e1: E, e2: E) -> E {
    Rc::new(Expr::App(lam(vec![x], e2), vec![e1]))
}

/// `Seq e1 e2 := Let BAnon e1 e2` (lang.v:639@4b96b6d).
pub fn seq(e1: E, e2: E) -> E {
    let_(Binder::Anon, e1, e2)
}

/// `Skip := Seq (Lit LitPoison) (Lit LitPoison)` (lang.v:643@4b96b6d).
pub fn skip() -> E {
    seq(Expr::poison(), Expr::poison())
}

/// `If e0 e1 e2 := Case e0 [e2; e1]` (lang.v:645@4b96b6d): the else branch
/// is branch 0, because `false` is `0`.
pub fn if_(e0: E, e1: E, e2: E) -> E {
    Rc::new(Expr::Case(e0, vec![e2, e1]))
}

/// `Newlft := Lit LitPoison` (lang.v:646@4b96b6d).
pub fn newlft() -> E {
    Expr::poison()
}

/// `Endlft := Skip` (lang.v:647@4b96b6d).
pub fn endlft() -> E {
    skip()
}

/// `lit_of_bool` (lang.v:171-175@4b96b6d): `true` is 1, `false` is 0.
pub fn lit_of_bool(b: bool) -> BaseLit {
    BaseLit::Int(if b { 1 } else { 0 })
}

impl fmt::Display for Loc {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "({}, {})", self.block, self.offset)
    }
}
