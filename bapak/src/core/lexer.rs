//! Lexer for core λRust concrete syntax (ADR-17).
//!
//! The syntax follows the Coq notations of the spec's Appendix A
//! (notation.v@4b96b6d), with ASCII spellings for the Unicode symbols:
//!
//! | Unicode | ASCII |
//! |---|---|
//! | `λ:` | `fun:` |
//! | `☠` | `poison` |
//! | `!ˢᶜ` | `!sc` |
//! | `<-ˢᶜ` | `<-sc` |
//! | `+ₗ` | `+l` |
//! | `≤` | `<=` |
//! | `→` | `->` |
//!
//! Comments are Coq's nested `(* … *)` and `//` to end of line.

use std::fmt;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Tok {
    /// A quoted variable name, as in Coq: `"x"`.
    Str(String),
    /// A bare identifier: a variable, a definition name, or an intrinsic.
    Ident(String),
    /// An unsigned integer literal (only valid after `#`).
    Int(i64),

    // Keywords that carry a colon, as in Coq (`rec:`, `let:`, ...).
    KwRec,
    KwLam,
    KwLet,
    KwIf,
    KwCase,
    KwFn,
    KwFnrec,
    KwLetcont,
    KwLetcall,
    KwCall,
    KwReturn,
    // Plain keywords.
    In,
    Then,
    Else,
    Of,
    Definition,
    Require,
    Import,
    Cas,
    Alloc,
    Free,
    Fork,
    Skip,
    Newlft,
    Endlft,
    True,
    False,
    Poison,
    KwLoc,
    Val,

    // Punctuation and operators.
    Hash,
    LBracket,
    RBracket,
    LParen,
    RParen,
    Semi,
    SemiSemi,
    Comma,
    ColonEq,
    Colon,
    Dot,
    Anon, // `<>`
    Underscore,
    Bang,
    BangSc,
    Arrow,
    ArrowSc,
    Plus,
    Minus,
    PlusL,
    Le,
    Lt,
    Eq,
    To, // `→` / `->`
    Eof,
}

impl fmt::Display for Tok {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let s = match self {
            Tok::Str(s) => return write!(f, "\"{s}\""),
            Tok::Ident(s) => return write!(f, "identifier `{s}`"),
            Tok::Int(n) => return write!(f, "integer {n}"),
            Tok::KwRec => "`rec:`",
            Tok::KwLam => "`λ:`",
            Tok::KwLet => "`let:`",
            Tok::KwIf => "`if:`",
            Tok::KwCase => "`case:`",
            Tok::KwFn => "`fn:`",
            Tok::KwFnrec => "`fnrec:`",
            Tok::KwLetcont => "`letcont:`",
            Tok::KwLetcall => "`letcall:`",
            Tok::KwCall => "`call:`",
            Tok::KwReturn => "`return:`",
            Tok::In => "`in`",
            Tok::Then => "`then`",
            Tok::Else => "`else`",
            Tok::Of => "`of`",
            Tok::Definition => "`Definition`",
            Tok::Require => "`Require`",
            Tok::Import => "`Import`",
            Tok::Cas => "`CAS`",
            Tok::Alloc => "`Alloc`",
            Tok::Free => "`Free`",
            Tok::Fork => "`Fork`",
            Tok::Skip => "`Skip`",
            Tok::Newlft => "`Newlft`",
            Tok::Endlft => "`Endlft`",
            Tok::True => "`true`",
            Tok::False => "`false`",
            Tok::Poison => "`☠`",
            Tok::KwLoc => "`loc`",
            Tok::Val => "`val`",
            Tok::Hash => "`#`",
            Tok::LBracket => "`[`",
            Tok::RBracket => "`]`",
            Tok::LParen => "`(`",
            Tok::RParen => "`)`",
            Tok::Semi => "`;`",
            Tok::SemiSemi => "`;;`",
            Tok::Comma => "`,`",
            Tok::ColonEq => "`:=`",
            Tok::Colon => "`:`",
            Tok::Dot => "`.`",
            Tok::Anon => "`<>`",
            Tok::Underscore => "`_`",
            Tok::Bang => "`!`",
            Tok::BangSc => "`!ˢᶜ`",
            Tok::Arrow => "`<-`",
            Tok::ArrowSc => "`<-ˢᶜ`",
            Tok::Plus => "`+`",
            Tok::Minus => "`-`",
            Tok::PlusL => "`+ₗ`",
            Tok::Le => "`≤`",
            Tok::Lt => "`<`",
            Tok::Eq => "`=`",
            Tok::To => "`→`",
            Tok::Eof => "end of input",
        };
        f.write_str(s)
    }
}

/// A 1-based source position.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Default)]
pub struct Pos {
    pub line: u32,
    pub col: u32,
}

impl fmt::Display for Pos {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}:{}", self.line, self.col)
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Token {
    pub tok: Tok,
    pub pos: Pos,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LexError {
    pub pos: Pos,
    pub message: String,
}

impl fmt::Display for LexError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}: {}", self.pos, self.message)
    }
}

impl std::error::Error for LexError {}

struct Lexer<'a> {
    chars: Vec<char>,
    i: usize,
    pos: Pos,
    _src: &'a str,
}

fn is_ident_start(c: char) -> bool {
    c.is_alphabetic() || c == '_'
}

fn is_ident_char(c: char) -> bool {
    c.is_alphanumeric() || c == '_' || c == '\''
}

pub fn tokenize(src: &str) -> Result<Vec<Token>, LexError> {
    let mut lx = Lexer {
        chars: src.chars().collect(),
        i: 0,
        pos: Pos { line: 1, col: 1 },
        _src: src,
    };
    let mut out = Vec::new();
    loop {
        lx.skip_trivia()?;
        let pos = lx.pos;
        let Some(c) = lx.peek(0) else {
            out.push(Token { tok: Tok::Eof, pos });
            return Ok(out);
        };
        let tok = lx.token(c)?;
        out.push(Token { tok, pos });
    }
}

impl Lexer<'_> {
    fn peek(&self, k: usize) -> Option<char> {
        self.chars.get(self.i + k).copied()
    }

    fn bump(&mut self) -> Option<char> {
        let c = self.peek(0)?;
        self.i += 1;
        if c == '\n' {
            self.pos.line += 1;
            self.pos.col = 1;
        } else {
            self.pos.col += 1;
        }
        Some(c)
    }

    fn err<T>(&self, message: impl Into<String>) -> Result<T, LexError> {
        Err(LexError {
            pos: self.pos,
            message: message.into(),
        })
    }

    /// Does the input at offset `k` start with `s`?
    fn starts_with(&self, k: usize, s: &str) -> bool {
        s.chars()
            .enumerate()
            .all(|(j, c)| self.peek(k + j) == Some(c))
    }

    /// `s` at offset `k`, not followed by an identifier character.
    fn word_at(&self, k: usize, s: &str) -> bool {
        self.starts_with(k, s) && !self.peek(k + s.chars().count()).is_some_and(is_ident_char)
    }

    fn skip_trivia(&mut self) -> Result<(), LexError> {
        loop {
            match self.peek(0) {
                Some(c) if c.is_whitespace() => {
                    self.bump();
                }
                Some('/') if self.peek(1) == Some('/') => {
                    while let Some(c) = self.peek(0) {
                        if c == '\n' {
                            break;
                        }
                        self.bump();
                    }
                }
                Some('(') if self.peek(1) == Some('*') => {
                    let start = self.pos;
                    self.bump();
                    self.bump();
                    let mut depth = 1;
                    while depth > 0 {
                        if self.starts_with(0, "(*") {
                            self.bump();
                            self.bump();
                            depth += 1;
                        } else if self.starts_with(0, "*)") {
                            self.bump();
                            self.bump();
                            depth -= 1;
                        } else if self.bump().is_none() {
                            return Err(LexError {
                                pos: start,
                                message: "unterminated comment".into(),
                            });
                        }
                    }
                }
                _ => return Ok(()),
            }
        }
    }

    fn token(&mut self, c: char) -> Result<Tok, LexError> {
        // Multi-character operators first.
        const SYMS: &[(&str, Tok)] = &[
            (";;", Tok::SemiSemi),
            (":=", Tok::ColonEq),
            ("<-ˢᶜ", Tok::ArrowSc),
            ("<>", Tok::Anon),
            ("<=", Tok::Le),
            ("->", Tok::To),
            ("!ˢᶜ", Tok::BangSc),
            ("+ₗ", Tok::PlusL),
            ("λ:", Tok::KwLam),
        ];
        for (s, t) in SYMS {
            if self.starts_with(0, s) {
                for _ in s.chars() {
                    self.bump();
                }
                return Ok(t.clone());
            }
        }
        // ASCII spellings that end in letters must not run into an identifier.
        for (s, t) in [
            ("<-sc", Tok::ArrowSc),
            ("!sc", Tok::BangSc),
            ("+l", Tok::PlusL),
        ] {
            if self.word_at(0, s) {
                for _ in s.chars() {
                    self.bump();
                }
                return Ok(t);
            }
        }
        if self.starts_with(0, "<-") {
            self.bump();
            self.bump();
            return Ok(Tok::Arrow);
        }
        let single = match c {
            '#' => Some(Tok::Hash),
            '[' => Some(Tok::LBracket),
            ']' => Some(Tok::RBracket),
            '(' => Some(Tok::LParen),
            ')' => Some(Tok::RParen),
            ';' => Some(Tok::Semi),
            ',' => Some(Tok::Comma),
            ':' => Some(Tok::Colon),
            '.' => Some(Tok::Dot),
            '!' => Some(Tok::Bang),
            '+' => Some(Tok::Plus),
            '-' => Some(Tok::Minus),
            '≤' => Some(Tok::Le),
            '<' => Some(Tok::Lt),
            '=' => Some(Tok::Eq),
            '→' => Some(Tok::To),
            '☠' => Some(Tok::Poison),
            _ => None,
        };
        if let Some(t) = single {
            self.bump();
            return Ok(t);
        }
        if c == '"' {
            return self.string();
        }
        if c.is_ascii_digit() {
            return self.int();
        }
        if is_ident_start(c) {
            return Ok(self.ident());
        }
        self.err(format!("unexpected character {c:?}"))
    }

    fn string(&mut self) -> Result<Tok, LexError> {
        let start = self.pos;
        self.bump();
        let mut s = String::new();
        loop {
            match self.bump() {
                Some('"') => return Ok(Tok::Str(s)),
                Some('\n') | None => {
                    return Err(LexError {
                        pos: start,
                        message: "unterminated variable name".into(),
                    });
                }
                Some(c) => s.push(c),
            }
        }
    }

    fn int(&mut self) -> Result<Tok, LexError> {
        let start = self.pos;
        let mut s = String::new();
        while let Some(c) = self.peek(0) {
            if c.is_ascii_digit() {
                s.push(c);
                self.bump();
            } else if c == '_' {
                self.bump();
            } else {
                break;
            }
        }
        // D1: literals must fit in i64. `#(-9223372036854775808)` is not
        // supported; write `#(-9223372036854775807) - #1`.
        s.parse::<i64>().map(Tok::Int).map_err(|_| LexError {
            pos: start,
            message: format!("integer literal {s} does not fit in 64 bits (deviation D1)"),
        })
    }

    fn ident(&mut self) -> Tok {
        let mut s = String::new();
        while let Some(c) = self.peek(0) {
            if is_ident_char(c) {
                s.push(c);
                self.bump();
            } else {
                break;
            }
        }
        // Coq-style keywords with a colon: `rec:` but not `x :=`.
        if self.peek(0) == Some(':') && self.peek(1) != Some('=') {
            let kw = match s.as_str() {
                "rec" => Some(Tok::KwRec),
                "fun" => Some(Tok::KwLam),
                "let" => Some(Tok::KwLet),
                "if" => Some(Tok::KwIf),
                "case" => Some(Tok::KwCase),
                "fn" => Some(Tok::KwFn),
                "fnrec" => Some(Tok::KwFnrec),
                "letcont" => Some(Tok::KwLetcont),
                "letcall" => Some(Tok::KwLetcall),
                "call" => Some(Tok::KwCall),
                "return" => Some(Tok::KwReturn),
                _ => None,
            };
            if let Some(kw) = kw {
                self.bump();
                return kw;
            }
        }
        match s.as_str() {
            "in" => Tok::In,
            "then" => Tok::Then,
            "else" => Tok::Else,
            "of" => Tok::Of,
            "Definition" => Tok::Definition,
            "Require" => Tok::Require,
            "Import" => Tok::Import,
            "CAS" => Tok::Cas,
            "Alloc" => Tok::Alloc,
            "Free" => Tok::Free,
            "Fork" => Tok::Fork,
            "Skip" => Tok::Skip,
            "Newlft" => Tok::Newlft,
            "Endlft" => Tok::Endlft,
            "true" => Tok::True,
            "false" => Tok::False,
            "poison" => Tok::Poison,
            "loc" => Tok::KwLoc,
            "val" => Tok::Val,
            "_" => Tok::Underscore,
            _ => Tok::Ident(s),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn toks(src: &str) -> Vec<Tok> {
        tokenize(src).unwrap().into_iter().map(|t| t.tok).collect()
    }

    #[test]
    fn unicode_and_ascii_spellings_agree() {
        assert_eq!(
            toks("λ: !ˢᶜ <-ˢᶜ +ₗ ≤ ☠ →"),
            toks("fun: !sc <-sc +l <= poison ->")
        );
    }

    #[test]
    fn colon_keywords_vs_assignment() {
        assert_eq!(
            toks("let: x := e"),
            vec![
                Tok::KwLet,
                Tok::Ident("x".into()),
                Tok::ColonEq,
                Tok::Ident("e".into()),
                Tok::Eof
            ]
        );
    }

    #[test]
    fn ascii_offset_does_not_eat_identifiers() {
        assert_eq!(
            toks("a +len"),
            vec![
                Tok::Ident("a".into()),
                Tok::Plus,
                Tok::Ident("len".into()),
                Tok::Eof
            ]
        );
    }

    #[test]
    fn nested_comments() {
        assert_eq!(
            toks("(* a (* b *) c *) #1 // x"),
            vec![Tok::Hash, Tok::Int(1), Tok::Eof]
        );
    }

    #[test]
    fn oversized_literal_is_an_error() {
        assert!(tokenize("#9223372036854775808").is_err());
    }
}
