//! Harness for `tests/minirust/` (ADR-15, ADR-20).
//!
//! Each `.bpk` file starts with a header of `// key: value` lines (see
//! `tests/minirust/README.md`). Files with `status: placeholder` are
//! skipped and listed. Every other file runs under the reference
//! interpreter with seeds `0..seeds` and must meet its `expect:` line.

use std::fs;
use std::path::{Path, PathBuf};

use bapak::interp::{Config, Stop, run_source};

struct Header {
    expect: String,
    status: String,
    layer: String,
    seeds: u64,
}

fn header(src: &str, file: &str) -> Header {
    let get = |key: &str| {
        src.lines()
            .take_while(|l| l.starts_with("//"))
            .find_map(|l| l.strip_prefix(&format!("// {key}:")))
            .map(|v| v.trim().to_string())
    };
    let need = |key: &str| get(key).unwrap_or_else(|| panic!("{file}: missing `{key}:` header"));
    Header {
        expect: need("expect"),
        status: need("status"),
        layer: get("layer").unwrap_or_default(),
        seeds: get("seeds").map_or(1, |s| s.parse().expect("seeds")),
    }
}

fn corpus() -> Vec<PathBuf> {
    let root = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("tests/minirust");
    let mut files = Vec::new();
    for dir in ["pass", "trap", "ub", "typeerr"] {
        for e in fs::read_dir(root.join(dir)).unwrap() {
            let p = e.unwrap().path();
            if p.extension().is_some_and(|x| x == "bpk") {
                files.push(p);
            }
        }
    }
    files.sort();
    files
}

fn rel(p: &Path) -> String {
    let s = p.to_string_lossy();
    s[s.find("tests/minirust/").unwrap() + "tests/minirust/".len()..].to_string()
}

/// Expected outputs for a `pass`/`pass-nondet` test: the sibling `.stdout`
/// file, whose alternatives (for `pass-nondet`) are separated by a line
/// `--- or ---`.
fn expected_stdout(p: &Path) -> Vec<String> {
    let s = fs::read_to_string(p.with_extension("stdout"))
        .unwrap_or_else(|_| panic!("{}: missing .stdout", rel(p)));
    s.split("--- or ---\n").map(str::to_string).collect()
}

fn check(p: &Path) -> Result<(), String> {
    let file = rel(p);
    let src = fs::read_to_string(p).unwrap();
    let h = header(&src, &file);
    if h.layer != "core" {
        return Err(format!("{file}: ported tests must say `layer: core`"));
    }
    let mut kind = h.expect.split_whitespace();
    let what = kind.next().unwrap_or("");
    let tag = kind.next().unwrap_or("");
    let mut runs = Vec::new();
    for seed in 0..h.seeds {
        let cfg = Config {
            seed,
            ..Config::default()
        };
        let run = run_source(&file, &src, &cfg).map_err(|e| format!("{e}"))?;
        let out = String::from_utf8_lossy(&run.stdout).into_owned();
        runs.push((seed, run.stop, out));
    }
    let ok_stop = |s: &Stop| matches!(s, Stop::Value(_) | Stop::Exit(0));
    match what {
        "pass" => {
            let want = &expected_stdout(p)[0];
            for (seed, stop, out) in &runs {
                if !ok_stop(stop) {
                    return Err(format!(
                        "{file} (seed {seed}): {stop}\nstdout so far:\n{out}"
                    ));
                }
                if out != want {
                    return Err(format!(
                        "{file} (seed {seed}): stdout\n{out}\nexpected\n{want}"
                    ));
                }
            }
        }
        "pass-nondet" => {
            let alts = expected_stdout(p);
            let mut seen = vec![false; alts.len()];
            for (seed, stop, out) in &runs {
                if !ok_stop(stop) {
                    return Err(format!("{file} (seed {seed}): {stop}"));
                }
                match alts.iter().position(|a| a == out) {
                    Some(i) => seen[i] = true,
                    None => return Err(format!("{file} (seed {seed}): unexpected stdout\n{out}")),
                }
            }
            if let Some(i) = seen.iter().position(|s| !s) {
                return Err(format!(
                    "{file}: outcome {:?} never observed in {} seeds",
                    alts[i], h.seeds
                ));
            }
        }
        "trap" | "ub" => {
            let mut hits = 0;
            for (seed, stop, _) in &runs {
                let got = match stop {
                    Stop::Trap { kind, .. } if what == "trap" => Some(kind.tag()),
                    Stop::Ub { kind, .. } if what == "ub" => Some(kind.tag()),
                    _ => None,
                };
                match got {
                    Some(t) if t == tag => hits += 1,
                    // With several seeds, a schedule may miss the UB (it
                    // then has to finish normally).
                    None if h.seeds > 1 && ok_stop(stop) => {}
                    _ => {
                        return Err(format!(
                            "{file} (seed {seed}): expected {what} {tag}, got {stop}"
                        ));
                    }
                }
            }
            if hits == 0 {
                return Err(format!(
                    "{file}: {what} {tag} never observed in {} seeds",
                    h.seeds
                ));
            }
        }
        _ => return Err(format!("{file}: cannot check `expect: {}` yet", h.expect)),
    }
    Ok(())
}

#[test]
fn minirust_corpus() {
    let mut failures = Vec::new();
    let mut skipped = Vec::new();
    let mut ran = 0;
    for p in corpus() {
        let src = fs::read_to_string(&p).unwrap();
        let h = header(&src, &rel(&p));
        if h.status.starts_with("placeholder") {
            skipped.push(rel(&p));
            continue;
        }
        assert!(
            h.status.starts_with("ported"),
            "{}: bad status {}",
            rel(&p),
            h.status
        );
        ran += 1;
        if let Err(e) = check(&p) {
            failures.push(e);
        }
    }
    eprintln!(
        "minirust: {ran} ran, {} skipped (placeholders): {skipped:?}",
        skipped.len()
    );
    assert!(
        failures.is_empty(),
        "{} failure(s):\n\n{}",
        failures.len(),
        failures.join("\n\n")
    );
    // Only the M2 type-checker tests may still be placeholders.
    for s in &skipped {
        assert!(s.starts_with("typeerr/"), "{s} is still a placeholder");
    }
}
