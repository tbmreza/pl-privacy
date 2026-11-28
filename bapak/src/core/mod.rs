//! Core λRust: the untyped language of `docs/lambda-rust-spec.md`.
//!
//! - [`syntax`]: the AST (spec §1).
//! - [`lexer`], [`parser`], [`print`]: concrete syntax (ADR-17).
//! - [`subst`]: closedness and substitution (spec §1.4, §2).
//! - [`program`]: `Definition`/`Require` linking (ADR-17).

pub mod lexer;
pub mod parser;
pub mod print;
pub mod program;
pub mod subst;
pub mod syntax;
