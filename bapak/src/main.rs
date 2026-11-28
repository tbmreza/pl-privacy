//! `bapak` command-line driver.
//!
//! ```text
//! bapak fmt   FILE   parse FILE and print it in canonical notation
//! bapak check FILE   parse and link FILE (Require/Definition, closedness)
//! bapak run [--seed N] [--fuel N] FILE
//!                    run `main []` in the reference interpreter
//! ```
//!
//! `run` exit status: the `__exit` code, or 0 when `main` returns; 1 for a
//! parse or link error; 2 for bad usage; 3 for undefined behaviour; 4 for a
//! trap (overflow, `__abort`); 5 when out of fuel.

use std::process::ExitCode;

use std::io::Write;

use bapak::core::{parser, print, program};
use bapak::interp::{self, Config, Stop};

fn usage() -> ExitCode {
    eprintln!("usage: bapak (fmt|check) FILE\n       bapak run [--seed N] [--fuel N] FILE");
    ExitCode::from(2)
}

fn main() -> ExitCode {
    let mut args: Vec<String> = std::env::args().skip(1).collect();
    let mut cfg = Config::default();
    if args.first().is_some_and(|a| a == "run") {
        let i = 1;
        while i + 1 < args.len() {
            let target = match args[i].as_str() {
                "--seed" => &mut cfg.seed,
                "--fuel" => &mut cfg.fuel,
                _ => break,
            };
            let Ok(n) = args[i + 1].parse() else {
                return usage();
            };
            *target = n;
            args.drain(i..i + 2);
        }
    }
    let [cmd, file] = args.as_slice() else {
        return usage();
    };
    let src = match std::fs::read_to_string(file) {
        Ok(s) => s,
        Err(e) => {
            eprintln!("{file}: {e}");
            return ExitCode::from(2);
        }
    };
    match cmd.as_str() {
        "fmt" => match parser::parse_program(&src) {
            Ok(p) => {
                print!("{}", print::print_program(&p));
                ExitCode::SUCCESS
            }
            Err(e) => {
                eprintln!("{file}:{e}");
                ExitCode::FAILURE
            }
        },
        "check" => match program::load(file, &src) {
            Ok(_) => ExitCode::SUCCESS,
            Err(e) => {
                eprintln!("{e}");
                ExitCode::FAILURE
            }
        },
        "run" => {
            cfg.real_stdin = true;
            let run = match interp::run_source(file, &src, &cfg) {
                Ok(r) => r,
                Err(e) => {
                    eprintln!("{e}");
                    return ExitCode::FAILURE;
                }
            };
            let mut out = std::io::stdout();
            let _ = out.write_all(&run.stdout);
            let _ = out.flush();
            match run.stop {
                Stop::Value(_) => ExitCode::SUCCESS,
                Stop::Exit(n) => ExitCode::from(n as u8),
                ref s @ Stop::Ub { .. } => {
                    eprintln!("{file}: {s}");
                    ExitCode::from(3)
                }
                ref s @ Stop::Trap { .. } => {
                    eprintln!("{file}: {s}");
                    ExitCode::from(4)
                }
                ref s @ Stop::OutOfFuel => {
                    eprintln!("{file}: {s} after {} steps", run.steps);
                    ExitCode::from(5)
                }
            }
        }
        _ => usage(),
    }
}
