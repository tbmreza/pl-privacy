//! The M1 reference interpreter for core λRust (ADR-7, ADR-19).
//!
//! It runs the thread-pool semantics of spec §7: a configuration is a list
//! of threads and a heap; each step picks a thread (seeded random scheduler,
//! ADR-11), and steps it with one head rule of spec §6 under the evaluation
//! contexts of spec §4. The run ends when:
//!
//! - the main thread is a value (`Stop::Value`);
//! - a thread is stuck, which is UB (`Stop::Ub`, spec §7);
//! - two threads are about to make racing accesses, which is UB by
//!   `safe_nonracing` (`Stop::Ub` with `DataRace`, spec §9);
//! - `+`/`-` overflows (`Stop::Trap`, deviation D1) or `__abort` is called;
//! - `__exit n` is called (`Stop::Exit`, D3);
//! - the step budget runs out (`Stop::OutOfFuel`; not a semantic outcome).

pub mod heap;
pub mod race;
pub mod step;

use std::fmt;
use std::rc::Rc;

use crate::core::print::print_expr;
use crate::core::program::{LinkError, load};
use crate::core::syntax::*;
use heap::Heap;
use step::{Ctx, Step};

/// What kind of undefined behaviour a stuck thread exhibits. These are the
/// tags of `tests/minirust/README.md`, plus `Stuck` for every other stuck
/// term (wrong arity, `case` out of range, `+` on a location, ...).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum UbKind {
    UseAfterFree,
    OutOfBounds,
    Poison,
    BadFree,
    DataRace,
    Stuck,
}

impl UbKind {
    pub fn tag(self) -> &'static str {
        match self {
            UbKind::UseAfterFree => "use-after-free",
            UbKind::OutOfBounds => "out-of-bounds",
            UbKind::Poison => "poison",
            UbKind::BadFree => "bad-free",
            UbKind::DataRace => "data-race",
            UbKind::Stuck => "stuck",
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TrapKind {
    /// Deviation D1: `+`, `-` or `+ₗ` left the 64-bit range.
    Overflow,
    /// `__abort []` (ADR-10).
    Abort,
    /// An interpreter resource limit (e.g. a huge `Alloc`). Not semantic.
    Limit,
}

impl TrapKind {
    pub fn tag(self) -> &'static str {
        match self {
            TrapKind::Overflow => "overflow",
            TrapKind::Abort => "abort",
            TrapKind::Limit => "resource-limit",
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Stop {
    /// The main thread became this value (printed).
    Value(String),
    Exit(i64),
    Trap {
        kind: TrapKind,
        message: String,
    },
    Ub {
        kind: UbKind,
        message: String,
        thread: usize,
    },
    OutOfFuel,
}

impl fmt::Display for Stop {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Stop::Value(v) => write!(f, "main returned {v}"),
            Stop::Exit(n) => write!(f, "exit({n})"),
            Stop::Trap { kind, message } => write!(f, "trap ({}): {message}", kind.tag()),
            Stop::Ub {
                kind,
                message,
                thread,
            } => {
                write!(
                    f,
                    "undefined behaviour ({}) in thread {thread}: {message}",
                    kind.tag()
                )
            }
            Stop::OutOfFuel => write!(f, "out of fuel"),
        }
    }
}

#[derive(Clone, Debug)]
pub struct Config {
    /// Scheduler seed (ADR-11).
    pub seed: u64,
    /// Maximum number of steps.
    pub fuel: u64,
    /// Bytes returned by `__read_byte`.
    pub stdin: Vec<u8>,
    /// Read the process's stdin after `stdin` is used up (CLI only). Read
    /// lazily, so a program that never calls `__read_byte` does not block.
    pub real_stdin: bool,
}

impl Default for Config {
    fn default() -> Self {
        Config {
            seed: 0,
            fuel: 20_000_000,
            stdin: Vec::new(),
            real_stdin: false,
        }
    }
}

#[derive(Clone, Debug)]
pub struct Run {
    pub stop: Stop,
    pub stdout: Vec<u8>,
    pub steps: u64,
    pub threads: usize,
}

/// Host side of the intrinsics (ADR-10, deviation D3).
#[derive(Debug, Default)]
pub struct Host {
    pub stdout: Vec<u8>,
    stdin: Vec<u8>,
    stdin_pos: usize,
    real_stdin: bool,
}

impl Host {
    fn call(&mut self, i: Intrinsic, args: &[E]) -> Step {
        if args.len() != i.arity() {
            return Step::Stuck(
                UbKind::Stuck,
                format!(
                    "{} takes {} argument(s), given {}",
                    i.name(),
                    i.arity(),
                    args.len()
                ),
            );
        }
        let int_arg = || match &*args[0] {
            Expr::Lit(BaseLit::Int(n)) => Ok(*n),
            Expr::Lit(BaseLit::Poison) => Err(UbKind::Poison),
            _ => Err(UbKind::Stuck),
        };
        match i {
            Intrinsic::WriteByte => match int_arg() {
                Ok(b @ 0..=255) => {
                    self.stdout.push(b as u8);
                    Step::Next(Expr::poison())
                }
                Ok(b) => Step::Stuck(UbKind::Stuck, format!("__write_byte [#{b}]: not a byte")),
                Err(k) => Step::Stuck(k, "__write_byte of a non-integer".into()),
            },
            Intrinsic::ReadByte => {
                let b = match self.stdin.get(self.stdin_pos) {
                    Some(&b) => {
                        self.stdin_pos += 1;
                        b as i64
                    }
                    None if self.real_stdin => {
                        use std::io::Read;
                        let mut buf = [0u8; 1];
                        match std::io::stdin().read(&mut buf) {
                            Ok(1) => buf[0] as i64,
                            _ => -1,
                        }
                    }
                    None => -1,
                };
                Step::Next(Expr::int(b))
            }
            Intrinsic::Exit => match int_arg() {
                Ok(n) => Step::Exit(n),
                Err(k) => Step::Stuck(k, "__exit of a non-integer".into()),
            },
            Intrinsic::Abort => Step::Trap(TrapKind::Abort, "__abort called".into()),
        }
    }
}

/// SplitMix64: a small deterministic generator (ADR-13: no dependencies).
struct Rng(u64);

impl Rng {
    fn below(&mut self, n: usize) -> usize {
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^= z >> 31;
        (z % n as u64) as usize
    }
}

fn short(e: &Expr) -> String {
    let s = print_expr(e);
    if s.chars().count() > 80 {
        format!("{}...", s.chars().take(77).collect::<String>())
    } else {
        s
    }
}

/// Runs the closed expression `main` (normally `main []`).
pub fn run(main: E, cfg: &Config) -> Run {
    let mut threads: Vec<E> = vec![main];
    let mut heap = Heap::default();
    let mut host = Host {
        stdin: cfg.stdin.clone(),
        real_stdin: cfg.real_stdin,
        ..Host::default()
    };
    let mut rng = Rng(cfg.seed);
    let mut steps = 0u64;
    let stop = loop {
        if threads[0].is_val() {
            break Stop::Value(short(&threads[0]));
        }
        if steps >= cfg.fuel {
            break Stop::OutOfFuel;
        }
        let runnable: Vec<usize> = (0..threads.len())
            .filter(|&i| !threads[i].is_val())
            .collect();
        // spec: nonracing_threadpool (races.v:69-71@4b96b6d), see race.rs.
        if runnable.len() > 1
            && let Some(r) = race::find_race(&threads, &heap)
        {
            break Stop::Ub {
                kind: UbKind::DataRace,
                message: format!(
                    "thread {} is about to make a(n) {} and thread {} a(n) {} of location {} (races.v:62-71)",
                    r.t1,
                    r.a1.describe(),
                    r.t2,
                    r.a2.describe(),
                    r.loc
                ),
                thread: r.t1,
            };
        }
        // spec §7: any thread may step.
        let t = runnable[rng.below(runnable.len())];
        let mut forked = Vec::new();
        let e = threads[t].clone();
        let result = step::step(
            &mut Ctx {
                heap: &mut heap,
                forked: &mut forked,
                host: &mut host,
            },
            &e,
        );
        steps += 1;
        match result {
            Step::Next(e2) => {
                threads[t] = e2;
                threads.extend(forked);
            }
            Step::Stuck(kind, message) => {
                break Stop::Ub {
                    kind,
                    message,
                    thread: t,
                };
            }
            Step::Trap(kind, message) => break Stop::Trap { kind, message },
            Step::Exit(n) => break Stop::Exit(n),
        }
    };
    Run {
        stop,
        stdout: host.stdout,
        steps,
        threads: threads.len(),
    }
}

/// Stack size for interpreter threads. Evaluation recurses along the
/// evaluation context, so deep non-tail recursion needs a deep stack.
pub const STACK: usize = 512 << 20;

/// Loads `src` (named `file` in errors), links it, and runs `main []` on a
/// thread with a [`STACK`]-sized stack.
pub fn run_source(file: &str, src: &str, cfg: &Config) -> Result<Run, LinkError> {
    let (file, src, cfg) = (file.to_string(), src.to_string(), cfg.clone());
    std::thread::Builder::new()
        .stack_size(STACK)
        .spawn(move || {
            let linked = load(&file, &src)?;
            let main = linked.main().ok_or_else(|| LinkError {
                file: file.clone(),
                pos: Default::default(),
                message: "no `main` definition".into(),
            })?;
            Ok(run(main, &cfg))
        })
        .expect("spawn interpreter thread")
        .join()
        .expect("interpreter thread panicked")
}

/// Runs a single expression with no definitions (for unit tests).
pub fn run_expr(src: &str) -> Run {
    let e: E = crate::core::parser::parse_expr(src).expect("parse");
    run(Rc::clone(&e), &Config::default())
}
