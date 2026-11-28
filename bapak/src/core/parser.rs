//! Recursive-descent parser for core λRust (ADR-17).
//!
//! Grammar, from loosest to tightest. The levels follow notation.v@4b96b6d
//! (spec Appendix A): binders and `if:`/`let:`/`case:` at 102 with bodies
//! that extend as far right as possible, `;;` at 100, `<-` at 80,
//! comparisons at 70, `+ - +ₗ` at 50 (left associative), `!` at 9.
//!
//! ```text
//! program := item*
//! item    := 'Require' 'Import'? IDENT '.'
//!          | 'Definition' IDENT (':' 'val')? ':=' expr '.'
//! expr    := 'let:' binder ':=' expr 'in' expr
//!          | 'if:' expr 'then' expr 'else' expr
//!          | 'case:' expr 'of' '[' expr (';' expr)* ']'
//!          | 'rec:' binder binders ':=' expr
//!          | 'λ:' binders ',' expr
//!          | 'fn:' binders ':=' expr  |  'fnrec:' binder binders ':=' expr
//!          | 'letcont:' binder binders ':=' expr 'in' expr
//!          | 'letcall:' binder ':=' prefix args 'in' expr
//!          | 'call:' prefix args '→' prefix
//!          | assign (';;' expr)?
//! assign  := cmp (('<-' | '<-ˢᶜ') cmp)?
//! cmp     := add (('≤' | '<' | '=') add)?
//! add     := app (('+' | '-' | '+ₗ') app)*
//! app     := 'CAS' prefix prefix prefix | 'Alloc' prefix
//!          | 'Free' prefix prefix | 'Fork' prefix
//!          | prefix args*
//! prefix  := '!' prefix | '!ˢᶜ' prefix | atom
//! atom    := '(' expr ')' | VAR | '#' lit | INTRINSIC
//!          | 'Skip' | 'Newlft' | 'Endlft' | 'return:'
//! lit     := INT | '(' '-'? INT ')' | 'true' | 'false' | '☠'
//!          | 'loc' '(' INT ',' INT ')'
//! args    := '[' (expr (';' expr)*)? ']'
//! binders := '[' (binder (';' binder)*)? ']'
//! binder  := VAR | '<>' | '_'
//! VAR     := STRING | IDENT
//! ```
//!
//! Derived forms are expanded to spec syntax while parsing, so the AST is
//! exactly the spec's `expr` (lang.v:32-44@4b96b6d).

use std::fmt;
use std::rc::Rc;

use super::lexer::{LexError, Pos, Tok, Token, tokenize};
use super::syntax::*;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ParseError {
    pub pos: Pos,
    pub message: String,
}

impl fmt::Display for ParseError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}: {}", self.pos, self.message)
    }
}

impl std::error::Error for ParseError {}

impl From<LexError> for ParseError {
    fn from(e: LexError) -> Self {
        ParseError {
            pos: e.pos,
            message: e.message,
        }
    }
}

pub type PResult<T> = Result<T, ParseError>;

/// A top-level item.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Item {
    /// `Require Import name.`: load `lib/<name>.bpk` first (ADR-17).
    Require { name: String, pos: Pos },
    /// `Definition name : val := e.`: a meta-level constant, as in Coq.
    Definition { name: String, body: E, pos: Pos },
}

#[derive(Clone, Debug, PartialEq, Eq, Default)]
pub struct Program {
    pub items: Vec<Item>,
}

pub fn parse_program(src: &str) -> PResult<Program> {
    let mut p = Parser::new(tokenize(src)?);
    let mut items = Vec::new();
    while !p.at(&Tok::Eof) {
        items.push(p.item()?);
    }
    Ok(Program { items })
}

/// Parses a single expression (the whole input).
pub fn parse_expr(src: &str) -> PResult<E> {
    let mut p = Parser::new(tokenize(src)?);
    let e = p.expr()?;
    p.expect(&Tok::Eof)?;
    Ok(e)
}

struct Parser {
    toks: Vec<Token>,
    i: usize,
}

impl Parser {
    fn new(toks: Vec<Token>) -> Self {
        Parser { toks, i: 0 }
    }

    fn peek(&self) -> &Tok {
        &self.toks[self.i].tok
    }

    fn pos(&self) -> Pos {
        self.toks[self.i].pos
    }

    fn bump(&mut self) -> Tok {
        let t = self.toks[self.i].tok.clone();
        if self.i + 1 < self.toks.len() {
            self.i += 1;
        }
        t
    }

    fn at(&self, t: &Tok) -> bool {
        self.peek() == t
    }

    fn eat(&mut self, t: &Tok) -> bool {
        if self.at(t) {
            self.bump();
            true
        } else {
            false
        }
    }

    fn expect(&mut self, t: &Tok) -> PResult<()> {
        if self.eat(t) {
            Ok(())
        } else {
            self.fail(&format!("{t}"))
        }
    }

    fn fail<T>(&self, wanted: &str) -> PResult<T> {
        Err(ParseError {
            pos: self.pos(),
            message: format!("expected {wanted}, found {}", self.peek()),
        })
    }

    // --- items ------------------------------------------------------------

    fn item(&mut self) -> PResult<Item> {
        let pos = self.pos();
        match self.peek() {
            Tok::Require => {
                self.bump();
                self.eat(&Tok::Import);
                let Tok::Ident(name) = self.bump() else {
                    return Err(ParseError {
                        pos,
                        message: "expected a library name after `Require`".into(),
                    });
                };
                self.expect(&Tok::Dot)?;
                Ok(Item::Require { name, pos })
            }
            Tok::Definition => {
                self.bump();
                let name = match self.bump() {
                    Tok::Ident(n) => n,
                    _ => {
                        return Err(ParseError {
                            pos,
                            message: "expected a name after `Definition`".into(),
                        });
                    }
                };
                if self.eat(&Tok::Colon) {
                    self.expect(&Tok::Val)?;
                }
                self.expect(&Tok::ColonEq)?;
                let body = self.expr()?;
                self.expect(&Tok::Dot)?;
                Ok(Item::Definition { name, body, pos })
            }
            _ => self.fail("`Definition` or `Require`"),
        }
    }

    // --- binders ----------------------------------------------------------

    fn binder(&mut self) -> PResult<Binder> {
        match self.peek().clone() {
            Tok::Str(s) | Tok::Ident(s) => {
                self.bump();
                Ok(Binder::named(&s))
            }
            Tok::Anon | Tok::Underscore => {
                self.bump();
                Ok(Binder::Anon)
            }
            _ => self.fail("a binder (\"x\", x, <> or _)"),
        }
    }

    fn binders(&mut self) -> PResult<Vec<Binder>> {
        self.expect(&Tok::LBracket)?;
        let mut v = Vec::new();
        if !self.at(&Tok::RBracket) {
            v.push(self.binder()?);
            while self.eat(&Tok::Semi) {
                v.push(self.binder()?);
            }
        }
        self.expect(&Tok::RBracket)?;
        Ok(v)
    }

    fn args(&mut self) -> PResult<Vec<E>> {
        self.expect(&Tok::LBracket)?;
        let mut v = Vec::new();
        if !self.at(&Tok::RBracket) {
            v.push(self.expr()?);
            while self.eat(&Tok::Semi) {
                v.push(self.expr()?);
            }
        }
        self.expect(&Tok::RBracket)?;
        Ok(v)
    }

    // --- expressions ------------------------------------------------------

    fn expr(&mut self) -> PResult<E> {
        match self.peek() {
            Tok::KwLet => {
                self.bump();
                let x = self.binder()?;
                self.expect(&Tok::ColonEq)?;
                let e1 = self.expr()?;
                self.expect(&Tok::In)?;
                let e2 = self.expr()?;
                Ok(let_(x, e1, e2))
            }
            Tok::KwIf => {
                self.bump();
                let c = self.expr()?;
                self.expect(&Tok::Then)?;
                let t = self.expr()?;
                self.expect(&Tok::Else)?;
                let e = self.expr()?;
                Ok(if_(c, t, e))
            }
            Tok::KwCase => {
                self.bump();
                let c = self.expr()?;
                self.expect(&Tok::Of)?;
                let el = self.args()?;
                Ok(Rc::new(Expr::Case(c, el)))
            }
            Tok::KwRec => {
                self.bump();
                let f = self.binder()?;
                let xl = self.binders()?;
                self.expect(&Tok::ColonEq)?;
                let e = self.expr()?;
                Ok(Rc::new(Expr::Rec(f, xl, e)))
            }
            Tok::KwLam => {
                self.bump();
                let xl = self.binders()?;
                self.expect(&Tok::Comma)?;
                let e = self.expr()?;
                Ok(lam(xl, e))
            }
            // notation.v:64-72: `fnrec: f xl := e` is `rec: f ("return"::xl) := e`.
            Tok::KwFn | Tok::KwFnrec => {
                let rec = self.bump() == Tok::KwFnrec;
                let f = if rec { self.binder()? } else { Binder::Anon };
                let mut xl = vec![Binder::named("return")];
                xl.extend(self.binders()?);
                self.expect(&Tok::ColonEq)?;
                let e = self.expr()?;
                Ok(Rc::new(Expr::Rec(f, xl, e)))
            }
            // notation.v:86-88: `(λ: [k], e2) [rec: k xl := e1]`.
            Tok::KwLetcont => {
                self.bump();
                let k = self.binder()?;
                let xl = self.binders()?;
                self.expect(&Tok::ColonEq)?;
                let e1 = self.expr()?;
                self.expect(&Tok::In)?;
                let e2 = self.expr()?;
                Ok(letcont(k, xl, e1, e2))
            }
            // notation.v:95-97.
            Tok::KwLetcall => {
                self.bump();
                let x = self.binder()?;
                self.expect(&Tok::ColonEq)?;
                let f = self.prefix()?;
                let args = self.args()?;
                self.expect(&Tok::In)?;
                let e = self.expr()?;
                let k = Binder::named("_k");
                Ok(letcont(k, vec![x], e, call(f, args, Expr::var("_k"))))
            }
            // notation.v:93-94.
            Tok::KwCall => {
                self.bump();
                let f = self.prefix()?;
                let args = self.args()?;
                self.expect(&Tok::To)?;
                let k = self.prefix()?;
                Ok(call(f, args, k))
            }
            _ => {
                let a = self.assign()?;
                if self.eat(&Tok::SemiSemi) {
                    let b = self.expr()?;
                    Ok(seq(a, b))
                } else {
                    Ok(a)
                }
            }
        }
    }

    fn assign(&mut self) -> PResult<E> {
        let a = self.cmp()?;
        let o = match self.peek() {
            Tok::Arrow => Order::Na1,
            Tok::ArrowSc => Order::Sc,
            _ => return Ok(a),
        };
        self.bump();
        let b = self.cmp()?;
        Ok(Rc::new(Expr::Write(o, a, b)))
    }

    fn cmp(&mut self) -> PResult<E> {
        let a = self.add()?;
        match self.peek() {
            Tok::Le => {
                self.bump();
                let b = self.add()?;
                Ok(Rc::new(Expr::BinOp(BinOp::Le, a, b)))
            }
            // notation.v:38: `e1 < e2` is `e1 + #1 ≤ e2`.
            Tok::Lt => {
                self.bump();
                let b = self.add()?;
                let a1 = Rc::new(Expr::BinOp(BinOp::Plus, a, Expr::int(1)));
                Ok(Rc::new(Expr::BinOp(BinOp::Le, a1, b)))
            }
            Tok::Eq => {
                self.bump();
                let b = self.add()?;
                Ok(Rc::new(Expr::BinOp(BinOp::Eq, a, b)))
            }
            _ => Ok(a),
        }
    }

    fn add(&mut self) -> PResult<E> {
        let mut a = self.app()?;
        loop {
            let op = match self.peek() {
                Tok::Plus => BinOp::Plus,
                Tok::Minus => BinOp::Minus,
                Tok::PlusL => BinOp::Offset,
                _ => return Ok(a),
            };
            self.bump();
            let b = self.app()?;
            a = Rc::new(Expr::BinOp(op, a, b));
        }
    }

    fn app(&mut self) -> PResult<E> {
        match self.peek() {
            Tok::Cas => {
                self.bump();
                let a = self.prefix()?;
                let b = self.prefix()?;
                let c = self.prefix()?;
                Ok(Rc::new(Expr::Cas(a, b, c)))
            }
            Tok::Alloc => {
                self.bump();
                Ok(Rc::new(Expr::Alloc(self.prefix()?)))
            }
            Tok::Free => {
                self.bump();
                let a = self.prefix()?;
                let b = self.prefix()?;
                Ok(Rc::new(Expr::Free(a, b)))
            }
            Tok::Fork => {
                self.bump();
                Ok(Rc::new(Expr::Fork(self.prefix()?)))
            }
            _ => {
                let mut f = self.prefix()?;
                while self.at(&Tok::LBracket) {
                    let args = self.args()?;
                    f = Rc::new(Expr::App(f, args));
                }
                Ok(f)
            }
        }
    }

    fn prefix(&mut self) -> PResult<E> {
        match self.peek() {
            Tok::Bang => {
                self.bump();
                Ok(Rc::new(Expr::Read(Order::Na1, self.prefix()?)))
            }
            Tok::BangSc => {
                self.bump();
                Ok(Rc::new(Expr::Read(Order::Sc, self.prefix()?)))
            }
            _ => self.atom(),
        }
    }

    fn atom(&mut self) -> PResult<E> {
        match self.peek().clone() {
            Tok::LParen => {
                self.bump();
                let e = self.expr()?;
                self.expect(&Tok::RParen)?;
                Ok(e)
            }
            Tok::Str(s) => {
                self.bump();
                Ok(Expr::var(&s))
            }
            Tok::Ident(s) => {
                self.bump();
                Ok(match Intrinsic::from_name(&s) {
                    Some(i) => Rc::new(Expr::Intrinsic(i)),
                    None => Expr::var(&s),
                })
            }
            Tok::KwReturn => {
                self.bump();
                Ok(Expr::var("return"))
            }
            Tok::Skip => {
                self.bump();
                Ok(skip())
            }
            Tok::Newlft => {
                self.bump();
                Ok(newlft())
            }
            Tok::Endlft => {
                self.bump();
                Ok(endlft())
            }
            Tok::Hash => {
                self.bump();
                Ok(Expr::lit(self.lit()?))
            }
            _ => self.fail("an expression"),
        }
    }

    fn lit(&mut self) -> PResult<BaseLit> {
        match self.peek().clone() {
            Tok::Int(n) => {
                self.bump();
                Ok(BaseLit::Int(n))
            }
            Tok::True => {
                self.bump();
                Ok(lit_of_bool(true))
            }
            Tok::False => {
                self.bump();
                Ok(lit_of_bool(false))
            }
            Tok::Poison => {
                self.bump();
                Ok(BaseLit::Poison)
            }
            Tok::LParen => {
                self.bump();
                let neg = self.eat(&Tok::Minus);
                let Tok::Int(n) = self.bump() else {
                    return self.fail("an integer");
                };
                self.expect(&Tok::RParen)?;
                Ok(BaseLit::Int(if neg { -n } else { n }))
            }
            Tok::KwLoc => {
                self.bump();
                self.expect(&Tok::LParen)?;
                let pos = self.pos();
                let Tok::Int(b) = self.bump() else {
                    return self.fail("a block number");
                };
                if b < 1 {
                    // spec: block : Set := positive (lang.v:9@4b96b6d).
                    return Err(ParseError {
                        pos,
                        message: "block numbers are positive".into(),
                    });
                }
                self.expect(&Tok::Comma)?;
                let neg = self.eat(&Tok::Minus);
                let Tok::Int(o) = self.bump() else {
                    return self.fail("an offset");
                };
                self.expect(&Tok::RParen)?;
                Ok(BaseLit::Loc(Loc {
                    block: b as u64,
                    offset: if neg { -o } else { o },
                }))
            }
            _ => self.fail("a literal after `#`"),
        }
    }
}

/// notation.v:86-88: `letcont: k xl := e1 in e2`.
fn letcont(k: Binder, xl: Vec<Binder>, e1: E, e2: E) -> E {
    Rc::new(Expr::App(
        lam(vec![k.clone()], e2),
        vec![Rc::new(Expr::Rec(k, xl, e1))],
    ))
}

/// notation.v:93-94: `call: f args → k` is `f ((λ: ["_r"], k ["_r"]) :: args)`.
fn call(f: E, args: Vec<E>, k: E) -> E {
    let ret = lam(
        vec![Binder::named("_r")],
        Rc::new(Expr::App(k, vec![Expr::var("_r")])),
    );
    let mut all = vec![ret];
    all.extend(args);
    Rc::new(Expr::App(f, all))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn precedence_matches_notation_levels() {
        // `;;` binds looser than `<-`, which binds looser than `+ₗ`.
        let e = parse_expr(r#""c" +ₗ #1 <- "v";; #☠"#).unwrap();
        let w = Rc::new(Expr::Write(
            Order::Na1,
            Rc::new(Expr::BinOp(BinOp::Offset, Expr::var("c"), Expr::int(1))),
            Expr::var("v"),
        ));
        assert_eq!(e, seq(w, Expr::poison()));
    }

    #[test]
    fn else_branch_extends_over_seq() {
        let e = parse_expr("if: #1 then #2 else #3 ;; #4").unwrap();
        assert_eq!(
            e,
            if_(Expr::int(1), Expr::int(2), seq(Expr::int(3), Expr::int(4)))
        );
    }

    #[test]
    fn lt_is_derived() {
        let a = parse_expr("x < y").unwrap();
        let b = parse_expr("x + #1 ≤ y").unwrap();
        assert_eq!(a, b);
    }

    #[test]
    fn negative_and_bool_literals() {
        assert_eq!(parse_expr("#(-1)").unwrap(), Expr::int(-1));
        assert_eq!(parse_expr("#true").unwrap(), Expr::int(1));
        assert_eq!(parse_expr("#false").unwrap(), Expr::int(0));
    }

    #[test]
    fn intrinsics_are_recognised() {
        assert_eq!(
            *parse_expr("__abort").unwrap(),
            Expr::Intrinsic(Intrinsic::Abort)
        );
    }

    #[test]
    fn definitions_and_requires() {
        let p = parse_program("Require Import prelude.\nDefinition f : val := λ: [], #1.").unwrap();
        assert_eq!(p.items.len(), 2);
    }

    #[test]
    fn error_has_position() {
        let e = parse_expr("let: x := in").unwrap_err();
        assert_eq!(e.pos.line, 1);
        assert!(e.message.contains("expected an expression"));
    }
}
