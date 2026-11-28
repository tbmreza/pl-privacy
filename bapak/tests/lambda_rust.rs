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

// --- M1: the examples run ------------------------------------------------

use bapak::interp::{Config, Stop, run_source};

/// Runs example `file` followed by `driver` (which defines `main`) under
/// several scheduler seeds, and returns the common stdout.
fn run_example(file: &str, driver: &str) -> String {
    let (_, src) = examples().into_iter().find(|(n, _)| n == file).unwrap();
    let full = format!(
        "Require Import prelude.\n{}\n{driver}",
        prefix_definitions(&src)
    );
    let mut out = None;
    for seed in 0..10 {
        let cfg = Config {
            seed,
            ..Config::default()
        };
        let run = run_source(file, &full, &cfg).unwrap_or_else(|e| panic!("{e}"));
        assert!(
            matches!(run.stop, Stop::Value(_)),
            "{file} seed {seed}: {}",
            run.stop
        );
        let s = String::from_utf8(run.stdout).unwrap();
        if let Some(prev) = &out {
            assert_eq!(prev, &s, "{file}: output depends on the schedule");
        }
        out = Some(s);
    }
    out.unwrap()
}

/// The examples define names the prelude also defines (`new`, `spawn`, ...).
/// Rename the example's definitions with an `ex_` prefix, including the one
/// cross-reference between them (`acquire` calls `try_acquire`).
fn prefix_definitions(src: &str) -> String {
    let p = parse_program(src).unwrap();
    let mut s = src.to_string();
    for item in p.items {
        if let Item::Definition { name, .. } = item {
            s = s.replace(
                &format!("Definition {name} "),
                &format!("Definition ex_{name} "),
            );
            for other in ["try_acquire [", "acquire ["] {
                if name == other.trim_end_matches(" [") {
                    s = s.replace(&format!(" {other}"), &format!(" ex_{other}"));
                }
            }
        }
    }
    s
}

#[test]
fn swap_runs() {
    let out = run_example(
        "swap.bpk",
        r#"Definition main : val := λ: [],
             let: "a" := Alloc #2 in let: "b" := Alloc #2 in
             "a" <- #1;; "a" +ₗ #1 <- #2;; "b" <- #3;; "b" +ₗ #1 <- #4;;
             ex_swap ["a"; "b"; #2];;
             print_int [!"a"];; print_int [!("a" +ₗ #1)];;
             print_int [!"b"];; print_int [!("b" +ₗ #1)]."#,
    );
    assert_eq!(out, "3\n4\n1\n2\n");
}

#[test]
fn memcpy_runs() {
    let out = run_example(
        "memcpy.bpk",
        r#"Definition main : val := λ: [],
             let: "src" := Alloc #3 in let: "dst" := Alloc #3 in
             "src" <- #7;; "src" +ₗ #1 <- #8;; "src" +ₗ #2 <- #9;;
             ex_memcpy ["dst"; #3; "src"];;
             print_int [!"dst" + !("dst" +ₗ #1) + !("dst" +ₗ #2)]."#,
    );
    assert_eq!(out, "24\n");
}

#[test]
fn new_delete_run() {
    let out = run_example(
        "new_delete.bpk",
        r#"Definition main : val := λ: [],
             let: "p" := ex_new [#2] in "p" <- #5;; print_int [!"p"];;
             ex_delete [#2; "p"];;
             let: "z" := ex_new [#0] in print_int ["z" = #0];; ex_delete [#0; "z"]."#,
    );
    assert_eq!(out, "5\n0\n");
}

#[test]
fn spawn_join_run() {
    let out = run_example(
        "spawn.bpk",
        r#"Definition main : val := λ: [],
             let: "h" := ex_spawn [λ: ["c"], ex_finish ["c"; #42]] in
             print_int [ex_join ["h"]]."#,
    );
    assert_eq!(out, "42\n");
}

#[test]
fn lock_runs() {
    let out = run_example(
        "lock.bpk",
        r#"Definition main : val := λ: [],
             let: "l" := Alloc #1 in ex_mklock_unlocked ["l"];;
             let: "x" := Alloc #1 in "x" <- #0;;
             let: "h" := spawn [λ: ["c"],
                 ex_acquire ["l"];; "x" <- !"x" + #1;; ex_release ["l"];; finish ["c"; #☠]] in
             ex_acquire ["l"];; "x" <- !"x" + #1;; ex_release ["l"];;
             join ["h"];;
             print_int [!"x"]."#,
    );
    assert_eq!(out, "2\n");
}

#[test]
fn arc_runs() {
    let out = run_example(
        "arc.bpk",
        r#"Definition main : val := λ: [],
             let: "a" := Alloc #2 in "a" <-ˢᶜ #1;; "a" +ₗ #1 <-ˢᶜ #1;;
             ex_clone_arc ["a"];;
             print_int [ex_strong_count ["a"]];;
             print_bool [ex_is_unique ["a"]];;
             print_bool [ex_drop_arc ["a"]];;
             print_bool [ex_is_unique ["a"]];;
             ex_downgrade ["a"];;
             print_int [ex_weak_count ["a"]];;
             print_bool [ex_upgrade ["a"]];;
             print_int [ex_try_unwrap_full ["a"]]."#,
    );
    // strong 2; not unique; drop -> strong 1, not last (false);
    // unique (weak 1, strong 1); downgrade -> weak 2; upgrade -> strong 2;
    // try_unwrap_full: CAS strong 1->0 fails -> 2.
    assert_eq!(out, "2\nfalse\nfalse\ntrue\n2\ntrue\n2\n");
}
