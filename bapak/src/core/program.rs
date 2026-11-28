//! Linking a program: resolving `Require Import` and unfolding
//! `Definition`s (ADR-17).
//!
//! λRust has no top-level definitions. In the Coq development a library is a
//! set of Gallina constants of type `val` (e.g. `Definition swap : val := …`,
//! spec Appendix B), and a client mentions them by name; Coq unfolds them. bapak
//! does the same at load time: each definition must be a **closed value**
//! (spec `to_val`, lang.v:79-85@4b96b6d), and later definitions refer to
//! earlier ones by substitution. Substituting a closed value is the spec's
//! `subst` (lang.v:128-143@4b96b6d). The linked program is the closed term
//! `main []`.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;
use std::rc::Rc;

use super::lexer::Pos;
use super::parser::{Item, Program, parse_program};
use super::subst::{first_free_var, free_vars, subst};
use super::syntax::*;

/// Libraries built into the binary, so linking is hermetic (ADR-13).
pub const BUILTIN_LIBS: &[(&str, &str)] = &[("prelude", include_str!("../../lib/prelude.bpk"))];

pub fn builtin_lib(name: &str) -> Option<&'static str> {
    BUILTIN_LIBS
        .iter()
        .find(|(n, _)| *n == name)
        .map(|(_, s)| *s)
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LinkError {
    pub file: String,
    pub pos: Pos,
    pub message: String,
}

impl fmt::Display for LinkError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}:{}: {}", self.file, self.pos, self.message)
    }
}

impl std::error::Error for LinkError {}

/// A linked program: every definition, unfolded and closed.
#[derive(Clone, Debug, Default)]
pub struct Linked {
    pub defs: BTreeMap<String, E>,
}

impl Linked {
    /// The program to run: `main []`.
    pub fn main(&self) -> Option<E> {
        self.defs
            .get("main")
            .map(|m| Rc::new(Expr::App(m.clone(), vec![])))
    }
}

/// Parses and links `src`. `file` names it in error messages.
pub fn load(file: &str, src: &str) -> Result<Linked, LinkError> {
    let prog = parse_program(src).map_err(|e| LinkError {
        file: file.into(),
        pos: e.pos,
        message: e.message,
    })?;
    let mut linked = Linked::default();
    let mut loaded = BTreeSet::new();
    link_into(file, &prog, &mut linked, &mut loaded, &mut Vec::new())?;
    Ok(linked)
}

fn link_into(
    file: &str,
    prog: &Program,
    linked: &mut Linked,
    loaded: &mut BTreeSet<String>,
    stack: &mut Vec<String>,
) -> Result<(), LinkError> {
    let err = |pos: Pos, message: String| LinkError {
        file: file.into(),
        pos,
        message,
    };
    for item in &prog.items {
        match item {
            Item::Require { name, pos } => {
                if loaded.contains(name) {
                    continue;
                }
                if stack.contains(name) {
                    return Err(err(*pos, format!("library `{name}` requires itself")));
                }
                let src = builtin_lib(name)
                    .ok_or_else(|| err(*pos, format!("unknown library `{name}`")))?;
                let lib_file = format!("lib/{name}.bpk");
                let lib = parse_program(src).map_err(|e| LinkError {
                    file: lib_file.clone(),
                    pos: e.pos,
                    message: e.message,
                })?;
                stack.push(name.clone());
                link_into(&lib_file, &lib, linked, loaded, stack)?;
                stack.pop();
                loaded.insert(name.clone());
            }
            Item::Definition { name, body, pos } => {
                if linked.defs.contains_key(name) {
                    return Err(err(*pos, format!("`{name}` is defined twice")));
                }
                let mut body = body.clone();
                for fv in free_vars(&body) {
                    if let Some(v) = linked.defs.get(&*fv) {
                        body = subst(&fv, v, &body);
                    }
                }
                if let Some(x) = first_free_var(&mut Vec::new(), &body) {
                    return Err(err(
                        *pos,
                        format!("unbound variable `{x}` in definition `{name}`"),
                    ));
                }
                if !body.is_val() {
                    return Err(err(
                        *pos,
                        format!(
                            "definition `{name}` is not a value (a definition is a Coq `val`: a literal or a function)"
                        ),
                    ));
                }
                linked.defs.insert(name.clone(), body);
            }
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn definitions_unfold_in_order() {
        let l = load("t", "Definition one := #1.\nDefinition f := λ: [], one.").unwrap();
        assert_eq!(**l.defs.get("f").unwrap(), *lam(vec![], Expr::int(1)));
    }

    #[test]
    fn unbound_variable_is_reported() {
        let e = load("t", "Definition f := λ: [], y.").unwrap_err();
        assert!(e.message.contains("unbound variable `y`"), "{e}");
    }

    #[test]
    fn definitions_must_be_values() {
        let e = load("t", "Definition f := #1 + #1.").unwrap_err();
        assert!(e.message.contains("not a value"), "{e}");
    }

    #[test]
    fn prelude_links() {
        let l = load(
            "t",
            "Require Import prelude.\nDefinition main := λ: [], print_int [#1].",
        )
        .unwrap();
        assert!(l.main().is_some());
    }
}
