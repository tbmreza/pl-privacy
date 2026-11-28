//! M0 exit criterion: the example programs of the spec (Appendix B, from
//! `theories/lang/lib/*.v@4b96b6d`) round-trip through parse and print.

use std::fs;
use std::path::PathBuf;

use bapak::core::parser::{Item, parse_expr, parse_program};
use bapak::core::print::{pretty_expr, print_expr, print_program};
use bapak::core::program::{BUILTIN_LIBS, load};

fn examples() -> Vec<(String, String)> {
    let dir = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("tests/lambda_rust");
    let mut v: Vec<_> = fs::read_dir(&dir)
        .unwrap()
        .map(|e| e.unwrap().path())
        .filter(|p| p.extension().is_some_and(|x| x == "bpk"))
        .map(|p| {
            let name = p.file_name().unwrap().to_string_lossy().into_owned();
            (name, fs::read_to_string(&p).unwrap())
        })
        .collect();
    v.sort();
    let names: Vec<_> = v.iter().map(|(n, _)| n.as_str()).collect();
    assert_eq!(
        names,
        [
            "arc.bpk",
            "lock.bpk",
            "memcpy.bpk",
            "new_delete.bpk",
            "spawn.bpk",
            "swap.bpk"
        ]
    );
    v
}

fn all_sources() -> Vec<(String, String)> {
    let mut v = examples();
    for (name, src) in BUILTIN_LIBS {
        v.push((format!("lib/{name}.bpk"), src.to_string()));
    }
    v
}

#[test]
fn examples_round_trip_through_print() {
    for (name, src) in all_sources() {
        let p1 = parse_program(&src).unwrap_or_else(|e| panic!("{name}:{e}"));
        let printed = print_program(&p1);
        let p2 =
            parse_program(&printed).unwrap_or_else(|e| panic!("{name} reprinted:{e}\n{printed}"));
        assert_eq!(p1, strip_pos(&p2, &p1), "{name}: AST changed\n{printed}");
        assert_eq!(
            printed,
            print_program(&p2),
            "{name}: printing is not idempotent"
        );
    }
}

#[test]
fn each_definition_round_trips_flat_and_pretty() {
    for (name, src) in all_sources() {
        for item in parse_program(&src).unwrap().items {
            let Item::Definition { name: d, body, .. } = item else {
                continue;
            };
            for printed in [print_expr(&body), pretty_expr(&body, 0)] {
                let again =
                    parse_expr(&printed).unwrap_or_else(|e| panic!("{name}/{d}: {e}\n{printed}"));
                assert_eq!(body, again, "{name}/{d}\n{printed}");
            }
        }
    }
}

#[test]
fn examples_link() {
    for (name, src) in examples() {
        let linked = load(&name, &src).unwrap_or_else(|e| panic!("{e}"));
        assert!(!linked.defs.is_empty());
    }
}

/// Source positions differ after reprinting; compare ASTs with `p1`'s.
fn strip_pos(
    p2: &bapak::core::parser::Program,
    p1: &bapak::core::parser::Program,
) -> bapak::core::parser::Program {
    let mut out = p2.clone();
    for (a, b) in out.items.iter_mut().zip(&p1.items) {
        match (a, b) {
            (Item::Definition { pos, .. }, Item::Definition { pos: p, .. })
            | (Item::Require { pos, .. }, Item::Require { pos: p, .. }) => *pos = *p,
            _ => {}
        }
    }
    out
}
