//! Pretty-printer for core λRust (ADR-17).
//!
//! Output uses the Coq notation of the spec's Appendix A, with Unicode
//! symbols and quoted variable names, so it can be compared with
//! `theories/lang/lib/*.v` side by side. `parse_expr(print(e)) == e` holds for
//! every expression (tested in `tests/lambda_rust.rs`).
//!
//! Derived forms are re-sugared where the AST matches their expansion:
//! `λ:`, `let:`, `;;` and `if:` (for a two-branch `Case`). Other derived
//! forms print as their expansion.

use std::fmt::Write;

use super::parser::{Item, Program};
use super::syntax::*;

// Precedence levels, loosest to tightest. Each matches a parser function.
const EXPR: u8 = 0;
const ASSIGN: u8 = 1;
const CMP: u8 = 2;
const ADD: u8 = 3;
const APP: u8 = 4;
const PREFIX: u8 = 5;

/// Prints `e` on one line.
pub fn print_expr(e: &Expr) -> String {
    let mut s = String::new();
    expr(&mut s, e, EXPR);
    s
}

const WIDTH: usize = 80;

/// Prints `e` laid out over several lines, in the style of
/// `theories/lang/lib/*.v`: a binder, `let:`, `;;` or `if:` that does not fit
/// in [`WIDTH`] columns breaks after its head and indents its body. Only
/// whitespace differs from [`print_expr`].
pub fn pretty_expr(e: &Expr, indent: usize) -> String {
    let mut s = String::new();
    block(&mut s, e, indent);
    s
}

fn block(s: &mut String, e: &Expr, indent: usize) {
    let flat = print_expr(e);
    if indent + flat.len() <= WIDTH && !flat.contains('\n') {
        s.push_str(&flat);
        return;
    }
    let nl = |s: &mut String, n: usize| {
        s.push('\n');
        s.extend(std::iter::repeat_n(' ', n));
    };
    match e {
        Expr::Rec(f, xl, body) => {
            match f {
                Binder::Anon => {
                    s.push_str("λ: ");
                    binders(s, xl);
                    s.push(',');
                }
                _ => {
                    s.push_str("rec: ");
                    binder(s, f);
                    s.push(' ');
                    binders(s, xl);
                    s.push_str(" :=");
                }
            }
            nl(s, indent + 2);
            block(s, body, indent + 2);
        }
        Expr::App(f, args) if as_let(f, args).is_some() => {
            let (x, e1, e2) = as_let(f, args).unwrap();
            match x {
                Binder::Anon => {
                    expr(s, e1, ASSIGN);
                    s.push_str(";;");
                }
                Binder::Named(_) => {
                    s.push_str("let: ");
                    binder(s, x);
                    s.push_str(" := ");
                    block(s, e1, indent + 2);
                    s.push_str(" in");
                }
            }
            nl(s, indent);
            block(s, e2, indent);
        }
        Expr::Case(c, el) if el.len() == 2 => {
            s.push_str("if: ");
            expr(s, c, EXPR);
            s.push_str(" then");
            nl(s, indent + 2);
            block(s, &el[1], indent + 2);
            nl(s, indent);
            s.push_str("else");
            nl(s, indent + 2);
            block(s, &el[0], indent + 2);
        }
        _ => s.push_str(&flat),
    }
}

pub fn print_program(p: &Program) -> String {
    let mut s = String::new();
    for item in &p.items {
        match item {
            Item::Require { name, .. } => {
                let _ = writeln!(s, "Require Import {name}.");
            }
            Item::Definition { name, body, .. } => {
                let _ = writeln!(s, "Definition {name} : val :=\n  {}.", pretty_expr(body, 2));
            }
        }
        s.push('\n');
    }
    if s.ends_with("\n\n") {
        s.pop();
    }
    s
}

pub fn lit(s: &mut String, l: &BaseLit) {
    match l {
        BaseLit::Poison => s.push_str("#☠"),
        BaseLit::Int(n) if *n < 0 => {
            let _ = write!(s, "#({n})");
        }
        BaseLit::Int(n) => {
            let _ = write!(s, "#{n}");
        }
        BaseLit::Loc(l) => {
            let _ = write!(s, "#loc({}, {})", l.block, l.offset);
        }
    }
}

fn var(s: &mut String, x: &str) {
    let _ = write!(s, "\"{x}\"");
}

fn binder(s: &mut String, b: &Binder) {
    match b {
        Binder::Anon => s.push_str("<>"),
        Binder::Named(x) => var(s, x),
    }
}

fn binders(s: &mut String, bs: &[Binder]) {
    s.push('[');
    for (i, b) in bs.iter().enumerate() {
        if i > 0 {
            s.push_str("; ");
        }
        binder(s, b);
    }
    s.push(']');
}

fn list(s: &mut String, es: &[E]) {
    s.push('[');
    for (i, e) in es.iter().enumerate() {
        if i > 0 {
            s.push_str("; ");
        }
        expr(s, e, EXPR);
    }
    s.push(']');
}

/// Level at which `e` is printed without parentheses.
fn level(e: &Expr) -> u8 {
    match e {
        Expr::Var(_) | Expr::Lit(_) | Expr::Intrinsic(_) => PREFIX + 1,
        Expr::Read(..) => PREFIX,
        Expr::Cas(..) | Expr::Alloc(_) | Expr::Free(..) | Expr::Fork(_) => APP,
        Expr::App(f, args) => {
            if as_let(f, args).is_some() {
                EXPR
            } else {
                APP
            }
        }
        Expr::BinOp(BinOp::Le | BinOp::Eq, ..) => CMP,
        Expr::BinOp(..) => ADD,
        Expr::Write(..) => ASSIGN,
        Expr::Rec(..) | Expr::Case(..) => EXPR,
    }
}

/// `App (Rec BAnon [x] e2) [e1]` is `let: x := e1 in e2` (lang.v:638@4b96b6d).
fn as_let<'a>(f: &'a E, args: &'a [E]) -> Option<(&'a Binder, &'a E, &'a E)> {
    match (&**f, args) {
        (Expr::Rec(Binder::Anon, xl, body), [e1]) if xl.len() == 1 => Some((&xl[0], e1, body)),
        _ => None,
    }
}

fn expr(s: &mut String, e: &Expr, ctx: u8) {
    if level(e) < ctx {
        s.push('(');
        expr(s, e, EXPR);
        s.push(')');
        return;
    }
    match e {
        Expr::Var(x) => var(s, x),
        Expr::Lit(l) => lit(s, l),
        Expr::Intrinsic(i) => s.push_str(i.name()),
        Expr::Rec(Binder::Anon, xl, body) => {
            s.push_str("λ: ");
            binders(s, xl);
            s.push_str(", ");
            expr(s, body, EXPR);
        }
        Expr::Rec(f, xl, body) => {
            s.push_str("rec: ");
            binder(s, f);
            s.push(' ');
            binders(s, xl);
            s.push_str(" := ");
            expr(s, body, EXPR);
        }
        Expr::App(f, args) => {
            if let Some((x, e1, e2)) = as_let(f, args) {
                match x {
                    Binder::Anon => {
                        expr(s, e1, ASSIGN);
                        s.push_str(";; ");
                    }
                    Binder::Named(_) => {
                        s.push_str("let: ");
                        binder(s, x);
                        s.push_str(" := ");
                        expr(s, e1, EXPR);
                        s.push_str(" in ");
                    }
                }
                expr(s, e2, EXPR);
            } else {
                // A chained application `f [a] [b]` needs no parentheses.
                let callee_ctx = if matches!(&**f, Expr::App(g, a) if as_let(g, a).is_none()) {
                    APP
                } else {
                    PREFIX
                };
                expr(s, f, callee_ctx);
                s.push(' ');
                list(s, args);
            }
        }
        Expr::BinOp(op, a, b) => {
            let (sym, l, r) = match op {
                BinOp::Plus => ("+", ADD, APP),
                BinOp::Minus => ("-", ADD, APP),
                BinOp::Offset => ("+ₗ", ADD, APP),
                BinOp::Le => ("≤", ADD, ADD),
                BinOp::Eq => ("=", ADD, ADD),
            };
            expr(s, a, l);
            let _ = write!(s, " {sym} ");
            expr(s, b, r);
        }
        Expr::Read(o, a) => {
            s.push_str(match o {
                Order::Sc => "!ˢᶜ",
                Order::Na1 => "!",
                // Na2Ord only arises during execution; it has no notation.
                Order::Na2 => "!ᴺᵃ²",
            });
            expr(s, a, PREFIX);
        }
        Expr::Write(o, a, b) => {
            expr(s, a, CMP);
            s.push_str(match o {
                Order::Sc => " <-ˢᶜ ",
                Order::Na1 => " <- ",
                Order::Na2 => " <-ᴺᵃ² ",
            });
            expr(s, b, CMP);
        }
        Expr::Cas(a, b, c) => {
            s.push_str("CAS ");
            expr(s, a, PREFIX);
            s.push(' ');
            expr(s, b, PREFIX);
            s.push(' ');
            expr(s, c, PREFIX);
        }
        Expr::Alloc(a) => {
            s.push_str("Alloc ");
            expr(s, a, PREFIX);
        }
        Expr::Free(a, b) => {
            s.push_str("Free ");
            expr(s, a, PREFIX);
            s.push(' ');
            expr(s, b, PREFIX);
        }
        Expr::Fork(a) => {
            s.push_str("Fork ");
            expr(s, a, PREFIX);
        }
        Expr::Case(c, el) if el.len() == 2 => {
            // lang.v:645@4b96b6d: `If e0 e1 e2 := Case e0 [e2; e1]`.
            s.push_str("if: ");
            expr(s, c, EXPR);
            s.push_str(" then ");
            expr(s, &el[1], EXPR);
            s.push_str(" else ");
            expr(s, &el[0], EXPR);
        }
        Expr::Case(c, el) => {
            s.push_str("case: ");
            expr(s, c, EXPR);
            s.push_str(" of ");
            list(s, el);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::super::parser::parse_expr;
    use super::*;

    fn rt(src: &str) {
        let e = parse_expr(src).unwrap();
        let printed = print_expr(&e);
        let e2 = parse_expr(&printed).unwrap_or_else(|err| panic!("{printed}\n{err}"));
        assert_eq!(e, e2, "printed as {printed}");
        assert_eq!(printed, print_expr(&e2));
    }

    #[test]
    fn round_trips() {
        rt(r#"let: "x" := #1 in "x" + #2"#);
        rt("(if: #1 then #2 else #3);; #4");
        rt("(#1;; #2);; #3");
        rt("#1 - (#2 - #3)");
        rt("(#1 ≤ #2) = #1");
        rt("!(!\"p\") <-ˢᶜ (λ: [], #1)");
        rt("CAS (\"l\" +ₗ #1) #(-1) (Alloc #2)");
        rt("case: #2 of [#0; #1; #2]");
        rt("(λ: [\"x\"; \"y\"], \"x\") [#1] [#2]");
        rt("(rec: \"f\" [] := \"f\" []) []");
        rt("Fork (#1;; #2)");
        rt("#loc(42, 1337)");
        rt("__write_byte [#65]");
    }

    #[test]
    fn if_and_let_print_as_sugar() {
        let e = parse_expr("if: #1 then #2 else #3").unwrap();
        assert_eq!(print_expr(&e), "if: #1 then #2 else #3");
        let e = parse_expr("let: x := #1 in x").unwrap();
        assert_eq!(print_expr(&e), "let: \"x\" := #1 in \"x\"");
    }
}
