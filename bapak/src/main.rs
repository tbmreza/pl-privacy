//! `bapak` command-line driver.
//!
//! ```text
//! bapak fmt   FILE   parse FILE and print it in canonical notation
//! bapak check FILE   parse and link FILE (Require/Definition, closedness)
//! ```

use std::process::ExitCode;

use bapak::core::{parser, print, program};

fn usage() -> ExitCode {
    eprintln!("usage: bapak (fmt|check) FILE");
    ExitCode::from(2)
}

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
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
        _ => usage(),
    }
}
