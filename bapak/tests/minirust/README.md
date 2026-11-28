# Tests ported from MiniRust

Test scenarios taken from [MiniRust](https://github.com/minirust/minirust)
and rewritten for bapak. See ADR-15 in [`../../ADR.md`](../../ADR.md) for why
and how. See [`NOTICE`](NOTICE) for the licence terms, and
[`INDEX.md`](INDEX.md) for what was done with every upstream test.

**Status:** every `.bpk` file here is a **placeholder**. It holds the header,
the porting notes and the upstream source in comments, but no bapak code yet.
The code gets written once the M0 grammar exists. A future test harness must
treat a file whose `status:` line says `placeholder` as skipped, not passed.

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
    `data-race`
  - type-error: `lifetime`, `blocked`

  These are tags for the harness to match against, not message texts. The
  interpreter and checker map their errors onto them.
- **`pass-nondet`**: run under many scheduler seeds and check the condition
  in the porting notes (for example, "both outcomes are observed").

`pass/` tests print through the std `print` helper, which depends on
milestone M5. Before then, a port may report its result through the exit
code (`__exit`) instead and note this in its header.

## Safe/unsafe twins

Most MiniRust UB tests appear here twice:

- the `unsafe` version in `ub/`, which the interpreter must catch at run time;
- a safe version in `typeerr/`, which the checker must reject at compile time.

For example, `ub/use_after_free` and `typeerr/return_ref_to_local`. Together
they test that the type checker rules out what the interpreter would report.
