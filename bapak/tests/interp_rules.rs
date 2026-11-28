//! M1: one test per rule of docs/lambda-rust-spec.md §6 and §9, checking the
//! interpreter against the spec on small terms.

use bapak::interp::{Config, Stop, TrapKind, UbKind, run_expr, run_source};

fn value(src: &str) -> String {
    match run_expr(src).stop {
        Stop::Value(v) => v,
        other => panic!("{src}\n  => {other}"),
    }
}

fn ub(src: &str) -> UbKind {
    match run_expr(src).stop {
        Stop::Ub { kind, .. } => kind,
        other => panic!("expected UB: {src}\n  => {other}"),
    }
}

fn trap(src: &str) -> TrapKind {
    match run_expr(src).stop {
        Stop::Trap { kind, .. } => kind,
        other => panic!("expected trap: {src}\n  => {other}"),
    }
}

// --- §5.4-5.5 BinOpS / bin_op_eval (lang.v:194-241) ------------------------

#[test]
fn binop_arith_and_compare() {
    assert_eq!(value("#2 + #3"), "#5");
    assert_eq!(value("#2 - #3"), "#(-1)");
    assert_eq!(value("#2 ≤ #3"), "#1");
    assert_eq!(value("#3 ≤ #2"), "#0");
    assert_eq!(value("#3 = #3"), "#1");
    assert_eq!(value("#3 = #4"), "#0");
}

#[test]
fn binop_offset_never_checks_bounds() {
    // BinOpOffset / shift_loc: no bounds check, block unchanged.
    assert_eq!(value("(Alloc #1) +ₗ #5"), "#loc(1, 5)");
    assert_eq!(value("(Alloc #1) +ₗ #(-1)"), "#loc(1, -1)");
}

#[test]
fn eq_on_locations() {
    // LocRefl / LocNeq.
    assert_eq!(value(r#"let: "l" := Alloc #1 in "l" = "l""#), "#1");
    assert_eq!(value(r#"(Alloc #1) = (Alloc #1)"#), "#0");
    // LocNeqNullR / LocNeqNullL.
    assert_eq!(value("(Alloc #1) = #0"), "#0");
    assert_eq!(value("#0 = (Alloc #1)"), "#0");
}

#[test]
fn eq_location_vs_nonzero_int_is_stuck() {
    assert_eq!(ub("(Alloc #1) = #1"), UbKind::Stuck);
}

#[test]
fn poison_in_arithmetic_or_comparison_is_stuck() {
    // lang.v:169-170: poison is stuck except for memory reads/writes.
    assert_eq!(ub("#☠ + #1"), UbKind::Poison);
    assert_eq!(ub("#☠ = #☠"), UbKind::Poison);
    assert_eq!(ub("#☠ ≤ #0"), UbKind::Poison);
}

#[test]
fn arithmetic_on_locations_is_stuck() {
    assert_eq!(ub("(Alloc #1) + #1"), UbKind::Stuck);
    assert_eq!(ub("#1 +ₗ #1"), UbKind::Stuck);
}

#[test]
fn overflow_traps_d1() {
    assert_eq!(trap("#9223372036854775807 + #1"), TrapKind::Overflow);
    assert_eq!(trap("#(-9223372036854775807) - #2"), TrapKind::Overflow);
}

// --- §6.2 BetaS (lang.v:242-246) ------------------------------------------

#[test]
fn beta_substitutes_self_and_args() {
    assert_eq!(
        value(r#"(rec: "f" ["n"] := if: "n" = #0 then #7 else "f" ["n" - #1]) [#3]"#),
        "#7"
    );
}

#[test]
fn beta_arity_mismatch_is_stuck() {
    assert_eq!(ub(r#"(λ: ["x"], "x") []"#), UbKind::Stuck);
    assert_eq!(ub(r#"(λ: [], #1) [#2]"#), UbKind::Stuck);
}

#[test]
fn beta_duplicate_binders_last_wins() {
    // subst_l applies the last binder's substitution first.
    assert_eq!(value(r#"(λ: ["x"; "x"], "x") [#1; #2]"#), "#2");
    assert_eq!(value(r#"(rec: "x" ["x"] := "x") [#5]"#), "#5");
}

#[test]
fn calling_a_literal_is_stuck() {
    assert_eq!(ub("#1 []"), UbKind::Stuck);
    assert_eq!(ub("#☠ []"), UbKind::Poison);
}

#[test]
fn evaluation_is_left_to_right() {
    // The function position is evaluated before the arguments (AppLCtx);
    // here it is stuck first, so the stuck argument is never reached.
    match run_expr(r#"(#☠ + #1) [#1 = (Alloc #1)]"#).stop {
        Stop::Ub { kind, .. } => assert_eq!(kind, UbKind::Poison),
        other => panic!("{other}"),
    }
}

// --- §6.3 / 6.4 reads and writes (lang.v:247-282) ---------------------------

#[test]
fn write_then_read_returns_value_and_write_returns_poison() {
    assert_eq!(value(r#"let: "l" := Alloc #1 in "l" <- #4;; !"l""#), "#4");
    assert_eq!(
        value(r#"let: "l" := Alloc #1 in "l" <-ˢᶜ #4;; !ˢᶜ"l""#),
        "#4"
    );
    assert_eq!(value(r#"let: "l" := Alloc #1 in "l" <- #4"#), "#☠");
}

#[test]
fn reading_poison_is_fine() {
    // init_mem fills with poison; ReadNa*S just returns it.
    assert_eq!(value(r#"!(Alloc #1)"#), "#☠");
    // Copying it is fine too.
    assert_eq!(
        value(r#"let: "a" := Alloc #1 in let: "b" := Alloc #1 in "b" <- !"a";; !"b""#),
        "#☠"
    );
}

#[test]
fn access_to_freed_block_is_use_after_free() {
    assert_eq!(
        ub(r#"let: "l" := Alloc #1 in Free #1 "l";; !"l""#),
        UbKind::UseAfterFree
    );
    assert_eq!(
        ub(r#"let: "l" := Alloc #1 in Free #1 "l";; "l" <- #1"#),
        UbKind::UseAfterFree
    );
}

#[test]
fn access_outside_block_is_out_of_bounds() {
    assert_eq!(ub(r#"!((Alloc #2) +ₗ #2)"#), UbKind::OutOfBounds);
    assert_eq!(ub(r#"!((Alloc #2) +ₗ #(-1))"#), UbKind::OutOfBounds);
    assert_eq!(ub(r#"!#loc(42, 1337)"#), UbKind::OutOfBounds);
}

#[test]
fn access_through_non_location_is_stuck() {
    assert_eq!(ub("!#1"), UbKind::Stuck);
    assert_eq!(ub("!#☠"), UbKind::Poison);
    assert_eq!(ub("#☠ <- #1"), UbKind::Poison);
}

// --- §6.5 CAS (lang.v:283-317) ---------------------------------------------

#[test]
fn cas_success_and_failure() {
    let p = r#"let: "l" := Alloc #1 in "l" <- #0;;
               let: "a" := CAS "l" #0 #1 in
               let: "b" := CAS "l" #0 #2 in
               "a" + "a" + "b" + !"l" + !"l" + !"l""#;
    // a = 1 (CasSucS), b = 0 (CasFailS), cell = 1.
    assert_eq!(value(p), "#5");
}

#[test]
fn cas_on_poison_is_stuck() {
    assert_eq!(ub(r#"CAS (Alloc #1) #0 #1"#), UbKind::Poison);
}

#[test]
fn cas_on_function_value_is_stuck() {
    assert_eq!(
        ub(r#"let: "l" := Alloc #1 in "l" <- (λ: [], #1);; CAS "l" #0 #1"#),
        UbKind::Stuck
    );
}

// --- §6.6 Alloc (lang.v:318-324) ------------------------------------------

#[test]
fn alloc_zero_or_negative_is_stuck() {
    assert_eq!(ub("Alloc #0"), UbKind::Stuck);
    assert_eq!(ub("Alloc #(-1)"), UbKind::Stuck);
}

#[test]
fn alloc_gives_fresh_blocks() {
    assert_eq!(
        value(r#"let: "a" := Alloc #1 in let: "b" := Alloc #1 in "b""#),
        "#loc(2, 0)"
    );
}

// --- §6.7 Free (lang.v:325-331) -------------------------------------------

#[test]
fn free_exact_block_succeeds() {
    assert_eq!(value(r#"Free #3 (Alloc #3)"#), "#☠");
}

#[test]
fn free_must_match_block_exactly() {
    assert_eq!(ub(r#"Free #2 (Alloc #3)"#), UbKind::BadFree);
    assert_eq!(ub(r#"Free #4 (Alloc #3)"#), UbKind::BadFree);
    assert_eq!(ub(r#"Free #2 ((Alloc #3) +ₗ #1)"#), UbKind::BadFree);
    assert_eq!(ub(r#"Free #1 #42"#), UbKind::BadFree);
    assert_eq!(
        ub(r#"let: "l" := Alloc #1 in Free #1 "l";; Free #1 "l""#),
        UbKind::BadFree
    );
    assert_eq!(ub(r#"Free #0 (Alloc #1)"#), UbKind::BadFree);
}

// --- §6.8 Case (lang.v:332-335) -------------------------------------------

#[test]
fn case_selects_branch_and_if_is_case() {
    assert_eq!(value("case: #2 of [#10; #11; #12]"), "#12");
    // If e0 e1 e2 := Case e0 [e2; e1]: else is branch 0.
    assert_eq!(value("if: #0 then #1 else #2"), "#2");
    assert_eq!(value("if: #1 then #1 else #2"), "#1");
}

#[test]
fn case_out_of_range_or_on_non_int_is_stuck() {
    assert_eq!(ub("case: #3 of [#0]"), UbKind::Stuck);
    assert_eq!(ub("case: #(-1) of [#0]"), UbKind::Stuck);
    // `if:` is a two-branch case, so only 0 and 1 are valid.
    assert_eq!(ub("if: #2 then #1 else #0"), UbKind::Stuck);
    assert_eq!(ub("if: #☠ then #1 else #0"), UbKind::Poison);
    assert_eq!(ub("if: (Alloc #1) then #1 else #0"), UbKind::Stuck);
}

// --- §6.9 Fork (lang.v:336-337) and §7 -------------------------------------

#[test]
fn fork_returns_poison_and_runs_thread() {
    let p = r#"let: "l" := Alloc #1 in "l" <-ˢᶜ #0;;
               Fork ("l" <-ˢᶜ #1);;
               (rec: "spin" [] := if: !ˢᶜ"l" then #9 else "spin" []) []"#;
    for seed in 0..10 {
        let cfg = Config {
            seed,
            ..Config::default()
        };
        let src = format!("Definition main : val := λ: [], {p}.");
        let run = run_source("t", &src, &cfg).unwrap();
        assert_eq!(run.stop, Stop::Value("#9".into()));
        assert_eq!(run.threads, 2);
    }
}

#[test]
fn stuck_forked_thread_is_ub() {
    let src = r#"Definition main : val := λ: [],
        let: "l" := Alloc #1 in "l" <-ˢᶜ #0;;
        Fork (#☠ + #1);;
        (rec: "spin" [] := if: !ˢᶜ"l" then #9 else "spin" []) []."#;
    let run = run_source("t", src, &Config::default()).unwrap();
    assert!(
        matches!(
            run.stop,
            Stop::Ub {
                kind: UbKind::Poison,
                thread: 1,
                ..
            }
        ),
        "{}",
        run.stop
    );
}

// --- Derived forms (lang.v:636-647) ----------------------------------------

#[test]
fn skip_newlft_endlft() {
    assert_eq!(value("Skip"), "#☠");
    assert_eq!(value("Newlft"), "#☠");
    assert_eq!(value("Endlft"), "#☠");
}

// --- §9 races (races.v) ------------------------------------------------------

/// Runs `main` with a child thread doing `child` and the main thread doing
/// `parent` on the shared cell `"l"`, both after a barrier, under `seeds`.
/// Returns how many seeds reported a data race, and panics on any other
/// failure.
fn race_count(child: &str, parent: &str, seeds: u64) -> u64 {
    let src = format!(
        r#"Definition main : val := λ: [],
            let: "l" := Alloc #1 in "l" <- #0;;
            let: "go" := Alloc #1 in "go" <-ˢᶜ #0;;
            let: "done" := Alloc #1 in "done" <-ˢᶜ #0;;
            Fork ((rec: "w" [] := if: !ˢᶜ"go" then #☠ else "w" []) [];;
                  {child};; "done" <-ˢᶜ #1);;
            "go" <-ˢᶜ #1;;
            {parent};;
            (rec: "j" [] := if: !ˢᶜ"done" then #☠ else "j" []) []."#
    );
    let mut races = 0;
    for seed in 0..seeds {
        let cfg = Config {
            seed,
            ..Config::default()
        };
        match run_source("t", &src, &cfg).unwrap().stop {
            Stop::Value(_) => {}
            Stop::Ub {
                kind: UbKind::DataRace,
                ..
            } => races += 1,
            other => panic!("{child} / {parent} seed {seed}: {other}"),
        }
    }
    races
}

#[test]
fn race_matrix_matches_spec_table() {
    let read_na = r#"!"l""#;
    let read_sc = r#"!ˢᶜ"l""#;
    let write_na = r#""l" <- #1"#;
    let write_sc = r#""l" <-ˢᶜ #1"#;
    let n = 200;
    // Non-racing pairs (spec §9.2): never reported.
    for (a, b) in [
        (read_sc, read_sc),
        (read_sc, write_sc),
        (write_sc, write_sc),
        (read_sc, read_na),
        (read_na, read_na),
    ] {
        assert_eq!(race_count(a, b, n), 0, "{a} / {b} must not race");
    }
    // Racing pairs: reported under some schedule.
    for (a, b) in [
        (read_sc, write_na),
        (write_sc, read_na),
        (write_sc, write_na),
        (read_na, write_na),
        (write_na, write_na),
    ] {
        assert!(race_count(a, b, n) > 0, "{a} / {b} must race");
    }
}

#[test]
fn free_races_with_reads() {
    let src = r#"Definition main : val := λ: [],
        let: "l" := Alloc #1 in "l" <-ˢᶜ #0;;
        Fork (!ˢᶜ"l");;
        Free #1 "l"."#;
    let mut seen = false;
    for seed in 0..200 {
        let cfg = Config {
            seed,
            ..Config::default()
        };
        match run_source("t", src, &cfg).unwrap().stop {
            Stop::Value(_) => {}
            Stop::Ub {
                kind: UbKind::DataRace | UbKind::UseAfterFree,
                ..
            } => seen = true,
            other => panic!("seed {seed}: {other}"),
        }
    }
    assert!(seen);
}
