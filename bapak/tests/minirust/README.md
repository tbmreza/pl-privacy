# Tests ported from MiniRust

Test scenarios taken from [MiniRust](https://github.com/minirust/minirust)
and rewritten for bapak. See ADR-15 in [`../../ADR.md`](../../ADR.md) for why
and how. See [`NOTICE`](NOTICE) for the licence terms, and
[`INDEX.md`](INDEX.md) for what was done with every upstream test.

**Status (M1):** every `pass/`, `trap/` and `ub/` test is ported to **core
λRust** (the syntax of ADR-17, using the prelude of ADR-18) and runs under the
reference interpreter in `cargo test` (`../minirust.rs`). The two `typeerr/`
tests are still placeholders: they need the M2 type checker. The harness
skips a file whose `status:` line says `placeholder` and lists it, and fails
if any placeholder is left outside `typeerr/`.

Where MiniRust and the λRust spec ([`docs/lambda-rust-spec.md`](../../docs/lambda-rust-spec.md))
disagree, the test follows the spec, and its porting notes say so under
`SPEC DIFFERS FROM MINIRUST`.

## Layout

| Directory | Meaning |
|---|---|
| `pass/` | Program runs to completion. Its stdout must equal the sibling `.stdout` file (an empty file means no output) |
| `trap/` | Program must stop through `__abort()`: integer overflow (D1), a failed std bounds check, or an explicit abort |
| `ub/` | Program has undefined behaviour inside `unsafe`. The interpreter must report it |
| `typeerr/` | Safe program that the type checker must reject |

## Header format

```
// upstream: <path in MiniRust>[ :: <#[test] fn names>]
// commit:   <MiniRust commit the test was taken from>
// expect:   pass | pass-nondet | trap <kind> | ub <kind> | type-error <kind>
// backend:  all | interp | check
// status:   placeholder | ported
// layer:    core            (ported tests; the language the body is written in)
// seeds:    N               (optional, default 1: run under scheduler seeds 0..N)
```

- **`backend`**
  - `all`: run under the interpreter and through the C backend, and require
    the same result from both.
  - `interp`: interpreter only. Used for concurrency (ADR-11) and for UB,
    which compiled C cannot detect.
  - `check`: type checker only.
- **Kinds**
  - trap: `overflow`, `abort`
  - ub: `use-after-free`, `out-of-bounds`, `poison`, `bad-free`,
    `data-race`, and `stuck` for any other stuck term (ADR-19)
  - type-error: `lifetime`, `blocked`

  These are tags for the harness to match against, not message texts. The
  interpreter and checker map their errors onto them.
- **`pass-nondet`**: run under every seed. The sibling `.stdout` lists the
  allowed outputs, separated by a line `--- or ---`. Every run must print one
  of them, and each must be printed by some run.
- **Several seeds** (`seeds:` > 1): a `pass` test must give the same stdout
  under every seed. A `ub`/`trap` test must hit the expected kind under at
  least one seed, and finish normally under the others.

`pass/` tests print with the prelude's `print_int`/`print_bool` (ADR-18),
one value per line, built on `__write_byte`. M5's std will replace them.

## Safe/unsafe twins

Most MiniRust UB tests appear here twice:

- the `unsafe` version in `ub/`, which the interpreter must catch at run time;
- a safe version in `typeerr/`, which the checker must reject at compile time.

For example, `ub/use_after_free` and `typeerr/return_ref_to_local`. Together
they test that the type checker rules out what the interpreter would report.
