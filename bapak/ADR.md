# ADR: `bapak`, a self-hosting compiler for λRust

- **Status:** Proposed (draft)
- **Date:** 2026-11-28
- **Scope:** everything under `bapak/`

> This is a working draft. Wherever it describes λRust, the normative source
> is [`docs/lambda-rust-spec.md`](docs/lambda-rust-spec.md), a transcription of
> the lambda-rust Coq development's `lang.v` and `races.v` at a pinned commit
> (ADR-16), not this file. If the two disagree, the spec wins and this ADR gets
> fixed.

---

## 1. Context

### 1.1 Goal

Build **bapak**, a compiler for λRust, the core calculus Ralf Jung et al.
formalized in *RustBelt* (POPL 2018) and developed further in Jung's PhD
thesis. The compiler must be **self-hosting**: its own source code is
written in (a thin surface syntax over) λRust, and it compiles itself to a
fixed point.

### 1.2 What λRust is (the parts that drive design)

λRust comes in two layers:

1. **An untyped operational language.** A lambda calculus with recursive
   functions (`rec f(x̄) := e`), integers, booleans, locations,
   pointer offsets (`e.n`), reads and writes tagged with an access mode
   (non-atomic or sequentially consistent), `CAS`, `alloc`, `free`,
   `case`, and `fork`. Memory is made of blocks of cells, where each cell
   holds one *basic value*. Locations are `(block, offset)` pairs.
   Uninitialized memory is *poison*. Non-atomic data races are undefined
   behaviour (UB).
2. **A typed fragment in continuation-passing style.** Function bodies are
   built from instructions `I` and function bodies `F`:
   - `let x = I in F`
   - `letcont k(x̄) := F₁ in F₂` (a local, recursive, second-class continuation)
   - `jump k(ȳ)` and `call f(ȳ) ret k`
   - `newlft; F` and `endlft; F` (explicit lifetime start and end)
   - `if`, and `case *p of F̄`
   - memory instructions: `new(n)`, `delete(n, p)`, `*p`, `p₁ := p₂`,
     `p₁ :=ₙ *p₂` (memcpy), and the `inj` writes for sum types.

   Types: `bool`, `int`, `ownₙ τ`, `&κ_mut τ`, `&κ_shr τ`, products `Π τ̄`,
   sums `Σ τ̄`, function types `∀α. fn(ϝ : E; τ̄) → τ`, and recursive types.
   Every type has a statically known **size** in cells.
   The typing judgments use an external lifetime context `E`, a local
   lifetime context `L`, a typing context `T` (where entries can be
   *blocked* until a lifetime ends, `†κ`), and a continuation context `K`.

Three properties of λRust make a compiler tractable, and shape the
decisions below:

- **Lifetimes are explicit** (`newlft`/`endlft`). No borrow inference or NLL
  is needed. Type checking is checking, not inference.
- **Continuations are second-class.** `letcont` and `jump` behave like MIR
  basic blocks with parameters. They lower to labelled blocks and `goto`,
  not to heap-allocated closures.
- **Type polymorphism lives at the meta level.** The RustBelt type system
  is stated for every `τ`, but a λRust *program* has no type variables. A
  generic library is a family of programs, one per instantiation.

Three properties make self-hosting hard:

- λRust has no strings, characters, I/O, or modules.
- Writing CPS by hand at compiler scale is impractical.
- `int` is the mathematical integers ℤ, and memory is an abstract model,
  not bytes.

### 1.3 Current state of `bapak/`

- A Rust 2024 crate with **no dependencies**.
- `lexer.rs`: a hand-written lexer that records byte offsets in its errors.
- `parser.rs`: recursive descent for statements and a Pratt parser for
  expressions, with an explicit binding-power table.
- `ast.rs` / `token.rs`: a toy imperative language with `let`, `if`/`else`,
  `for i in a..b`, assignment, and arithmetic and boolean operators.
- No type checker, interpreter, or backend.

The scaffolding (cursor, error types, Pratt loop, `Display`-based
pretty-printing) is reusable. The grammar and AST are not λRust and will be
replaced.

---

## 2. Decision summary

| #  | Decision | Choice |
|----|----------|--------|
| 1  | Language layering | Three IRs: **Surface → Typed λRust (CPS) → Core λRust (untyped)** |
| 2  | Fidelity | Typed and core layers mirror the paper/Coq syntax 1:1. Deviations are listed in §4 |
| 3  | Surface language | Direct-style sugar that desugars *only* into typed λRust. No new semantics |
| 4  | Type checking | Algorithmic checker for the RustBelt syntactic rules, driven by required annotations. No inference |
| 5  | Generics | Surface-level templates, monomorphized **before** type checking |
| 6  | `unsafe` | Untyped core code in `unsafe` regions is trusted. The standard library is written this way |
| 7  | Reference semantics | A UB-checking interpreter for core λRust, written in stage0 |
| 8  | Backend | **C11** source as the first and only v1 target |
| 9  | Data representation | One cell = one 64-bit word. `int` = `i64` that **traps on overflow** |
| 10 | Host interface | A small set of typed intrinsics (`read_byte`, `write_byte`, `exit`, `abort`) |
| 11 | Concurrency | `fork`/`CAS`/SC accesses are parsed, checked, and interpreted. No codegen for them in v1 |
| 12 | Bootstrap | Rust **stage0** in this crate → λRust **stage1** → fixed-point check at stage2/stage3 |
| 13 | Stage0 dependencies | Stay dependency-free. Output must be deterministic |
| 14 | Verification hook | Core AST shaped to pretty-print as Coq `lambda-rust` terms (stretch goal) |
| 15 | External test corpus | Hand-port the applicable MiniRust tests to `tests/minirust/`, with attribution and a full triage index |
| 16 | Normative spec | `docs/lambda-rust-spec.md`, transcribed from LambdaRust-coq `4b96b6d` `lang.v` + `races.v` |
| 17 | Core concrete syntax | Coq `notation.v` syntax (with ASCII spellings); programs are `Definition`s unfolded at load time, entry `main []` |
| 18 | Core prelude | A built-in core-λRust library (`lib/prelude.bpk`) standing in for `std` until M5 |
| 19 | Interpreter design | Substitution-based small-step over the spec's rules; seeded random scheduler; races checked with `nonracing_threadpool` |
| 20 | Porting the MiniRust tests | Ported to core λRust now; spec wins over MiniRust and porting notes; harness in `tests/minirust.rs` |

---

## 3. Decisions

### ADR-1: Three-layer IR pipeline

**Decision.**

```
source.bpk
  └─ lex / parse ─────────────► Surface AST
       └─ resolve + monomorphize
            └─ desugar ───────► Typed λRust (CPS: I / F, with annotations)
                 └─ typecheck   (E; L; K; T judgments)
                      └─ erase ► Core λRust (untyped, paper/Coq shape)
                           ├─ interpret   (reference semantics, UB checks)
                           └─ lower ────► Block IR ─► C11
```

**Why.** Each layer has exactly one consumer that cares about it. The type
checker sees only the paper's typed fragment, so its rules can be compared
with the paper side by side. The backend sees only the untyped core
language, which has a small operational semantics we can test against.

**Alternatives rejected.**
- *Type-check the surface language directly:* the checker would no longer
  correspond to RustBelt's rules, and that correspondence is the point of
  the project.
- *Go straight from typed λRust to C:* we would lose the untyped core that
  `unsafe` code is written in (ADR-6), and the target the interpreter runs.

### ADR-2: Fidelity to RustBelt, with deviations listed

**Decision.** The typed and core ASTs have one constructor per syntactic
form in the paper's figures. For the core layer the authority is
[`docs/lambda-rust-spec.md`](docs/lambda-rust-spec.md) (ADR-16); the typed
layer will be checked against the Coq `typing` modules at the same commit. Their names follow the paper. Any place where bapak's
semantics differ from λRust goes in §4, with a reason. Undocumented
deviations count as bugs.

**Consequence.** Pretty-printers for both layers must emit something a
reader can compare with the paper. This also enables ADR-14.

### ADR-3: Surface language is sugar only

**Decision.** Surface bapak adds conveniences that desugar mechanically into
typed λRust, and nothing else:

| Surface | Desugars to |
|---------|-------------|
| `fn f(x: τ) -> σ { … }` with direct-style `return` | `funrec f(x) ret k := F`, where `return e` ⇒ `jump k(e)` |
| nested expressions `f(g(x) + 1)` | ANF: a chain of `let` and `call … ret k` |
| `loop` / `while` / `break` / `continue` | recursive `letcont` + `jump` |
| `struct` / `enum` with named fields and variants | `Π` / `Σ` with offsets resolved by name |
| `match` | `case *p of …` |
| `'a: { … }` lifetime block | `newlft; … endlft;` (lifetime `'a` is explicit, not inferred) |
| string and byte literals | static `own` buffers of `int` cells (ADR-9) |
| `mod` / `use` | flattened into one namespace by name mangling. No separate compilation in v1 |

Not provided: closures, traits, method resolution, `impl` blocks, implicit
borrowing, or implicit deref. These are not part of λRust. Adding them would
put a second language design on the critical path to self-hosting.

**Why.** We need enough ergonomics to write a compiler of a few thousand
lines. Every surface feature must leave the type checker untouched.

### ADR-4: Algorithmic type checking with required annotations

**Decision.** Implement the RustBelt typing rules as a deterministic checker:

- **Required annotations:** function signatures (including lifetime
  parameters and the `E` inclusions), parameter types for every `letcont`,
  and explicit lifetime blocks (ADR-3). The surface language may fill in
  `letcont` annotations for the loops it generates itself, because it knows
  the types at the point where it generates the loop.
- **`T` as a linear map** from paths to types. Uses of non-`Copy` types
  (`own`, `&mut`) consume the entry. Borrowing turns `p : own τ` into
  `&κ_mut τ` plus a blocked `p :†κ own τ`. `endlft κ` unblocks it.
- **Lifetime inclusion** (`E`, `L` ⊢ κ₁ ⊑ κ₂) is decided by reachability
  over the finite inclusion graph.
- **Subtyping and context rewriting** are applied at fixed points only
  (joins at `jump`, at `call`, and at `case` arms). We do not search over
  the non-syntax-directed rules.
- **Diagnostics:** report the first error, with a source span, and exit.

**Alternatives rejected.** *Lifetime inference (NLL-style):* λRust does not
need it, and it is the single largest piece of `rustc`'s borrow checker.

**Risk.** Some programs the paper accepts may be rejected by a checker that
applies the non-deterministic rules at fixed points. Such programs are
recorded as test cases, and the strategy is revisited if they show up in the
compiler's own source code.

### ADR-5: Generics by monomorphization before type checking

**Decision.** Surface generics (`fn push<T>(v: &'a mut Vec<T>, x: T)`) are
templates. They are instantiated per use and then checked as ordinary λRust.
Lifetime polymorphism (`∀α`) stays first-class, as in the paper.

**Why.** It matches RustBelt's treatment of type polymorphism at the meta
level, and type sizes must be concrete for `new(n)` and `:=ₙ`. A
self-hosting compiler needs at least `Vec<T>`, `Box<T>`, and `Option<T>`
across several element types.

**Cost.** Type errors are reported per instantiation, and code size grows
with each instantiation. Both are acceptable at this scale.

### ADR-6: `unsafe` regions and a trusted standard library

**Decision.** `unsafe { … }` contains untyped core λRust, with a declared
typed interface at its boundary. Inside the region, only well-formedness
(scoping, arity) is checked. The standard library (`Vec`, growable byte
buffers, `Box`, `Option` helpers, string building) is written this way. This
mirrors how RustBelt verifies libraries semantically rather than
syntactically.

**Consequence.** All memory-safety bugs in practice live in `std` and
`unsafe` regions. They are covered by the interpreter's UB checks (ADR-7),
and optionally later by Iris proofs (ADR-14).

### ADR-7: A UB-checking reference interpreter for core λRust

**Decision.** Stage0 includes an interpreter for core λRust that follows the
operational semantics: block/offset locations, poison tracking, freed-block
detection, out-of-bounds offsets, and non-atomic race detection under
`fork`. Every UB is reported as a hard error. The interpreter is the oracle
for differential testing against the C backend.

**Why.** The compiled C cannot detect UB (ADR-9). Without an oracle, a
miscompilation and a UB-dependent test look the same.

### ADR-8: C11 as the backend target

**Decision.** Lower core λRust to a block IR (one C function per `funrec`,
one labelled block per `letcont`, parameters passed through local
variables), then emit portable C11. The output links with a tiny
`runtime.c` that provides the intrinsics (ADR-10), allocation, and traps.

- `call f(ȳ) ret k` ⇒ `x = f(ȳ); goto k;`
- `jump ret(v)`, where `ret` is the function's own return continuation ⇒
  `return v;`
- `jump k(ȳ)` to a local `letcont` ⇒ assign the parameters, then `goto k;`
- Variables are alpha-renamed to unique C identifiers, so lexical capture by
  a `letcont` becomes ordinary function-local scope.

**Alternatives considered.** x86-64 assembly (more work, one platform), WASM
(needs a host runtime for I/O), LLVM IR (a heavy dependency for stage0,
version churn). C gives portability and a debugger for free. A native
backend can be added later behind the same block IR.

**Constraint.** λRust functions are closed values (no environment). They map
directly to C function pointers, so no closure conversion is needed.

### ADR-9: Data representation

**Decision.**

- **One cell = one 64-bit word.** `int`, `bool`, locations, and function
  pointers each take one cell. This matches λRust, where every basic value
  takes one cell.
- **Sizes follow λRust:** `size(Π τ̄) = Σ size(τᵢ)`;
  `size(Σ τ̄) = 1 + max size(τᵢ)` (one tag cell); and `size(ownₙ τ) = 1`.
- **`new(n)`** ⇒ `calloc(n, 8)`, so poison is deterministically zero in
  compiled code. **`delete(n, p)`** ⇒ `free`.
- **`int` is `i64` and traps on overflow** (see deviation D1).
- **Bytes and text** are `int` cells holding values 0–255. This wastes space
  (one byte per 8-byte cell) but needs no new type. A packed `u8` type is
  deferred.

### ADR-10: Host interface through typed intrinsics

**Decision.** The only effects outside λRust are these primitive functions,
with fixed types:

```
__read_byte  : fn() -> int          // -1 on EOF
__write_byte : fn(int) -> ()
__exit       : fn(int) -> !
__abort      : fn() -> !            // also the target of traps
```

The compiler reads one source file from stdin and writes C to stdout:

```bash
bapak < main.bpk > main.c && cc -std=c11 -O2 main.c runtime.c -o main
```

**Why.** This is the smallest interface that lets a compiler be a program,
and it keeps all file system and argv handling out of the language.
Multi-file input is done by concatenation, or by a `mod` loader in stage1
once `__open` is added.

### ADR-11: Concurrency is semantics-only in v1

**Decision.** `fork`, `CAS`, and SC reads/writes are fully supported in the
AST, type checker, and interpreter. The interpreter explores interleavings
with a seeded random scheduler. The C backend rejects them with a clear
error until a pthreads/`<stdatomic.h>` lowering is added.

**Why.** The compiler itself is single-threaded, and concurrency codegen is
off the critical path to self-hosting. Interpreting it still lets us run the
paper's concurrent examples (e.g. `Mutex`- and `Arc`-style libraries)
through the UB checker.

### ADR-12: Bootstrap strategy

**Decision.**

1. **stage0** (Rust, this crate) implements the full pipeline: parser,
   checker, interpreter, and C backend.
2. **stage1** is the compiler rewritten in surface bapak under
   `bapak/bootstrap/`. stage0 compiles it to `stage1.c`.
3. `stage1` compiles its own source to `stage2.c`. `stage2` compiles it again
   to `stage3.c`.
4. **Fixed-point check:** `stage2.c` must equal `stage3.c` byte for byte. This
   runs in CI.

stage0 stays maintained as the trusted bootstrap. Generated C is **not**
committed in v1. Committing a C seed (as Zig does with its WASM seed) is
revisited if keeping stage0 in sync with stage1 becomes a burden.

**Alternative rejected.** *Write stage1 first and interpret it:* this gives
no compiled artifact to compare against, and it would need the interpreter
to be fast enough to run a compiler.

### ADR-13: Stage0 stays dependency-free and deterministic

**Decision.** No crates. Use `Vec`/`BTreeMap` (never `HashMap` iteration
order) wherever order can reach the output. Generate fresh names from
counters, never from addresses.

**Why.** The ADR-12 fixed-point check requires deterministic output. A small
trusted base is also in keeping with the rest of this repository.

### ADR-14: Coq export (stretch goal)

**Decision.** Keep the core AST isomorphic to the Coq `lambda-rust` `expr`
type, so that `--emit=coq` is a pretty-printer. `unsafe` library code
could then be stated and proved in Iris against RustBelt's semantic types.
This is optional, and no milestone depends on it.

### ADR-15: Port MiniRust's tests by hand

**Context.** MiniRust (Jung et al.) has a large test suite for Rust's
operational semantics, much of it about undefined behaviour. None of it can
be run by bapak directly:

- `tooling/minimize/tests` are Rust programs that MiniRust's tooling
  translates from rustc's MIR;
- `tooling/minitest` tests build MiniRust programs through its Rust API.

The tests' *scenarios* and *expected outcomes* are still useful, and
MiniRust is licensed MIT OR Apache-2.0.

**Decision.**

- Port the tests that have a λRust counterpart to `bapak/tests/minirust/`,
  rewriting each one in bapak by hand. There is no automatic translation.
- Keep the attribution: a `NOTICE` file, both upstream licence files, and in
  each test a header naming the upstream file and commit, plus the upstream
  source quoted in a comment.
- `INDEX.md` lists **every** upstream test as `ported`, `skip` or
  `deferred`, with a reason. Re-syncing with a newer MiniRust commit means
  diffing against that list.
- Where λRust's semantics differ, the expected outcome follows bapak and the
  header says so. Examples:
  - `overflow.rs` is inverted: it traps under D1 instead of wrapping.
  - Creating a dangling reference is not UB in λRust; only accessing it is.
  - Copying poison is fine in λRust; only using it is UB.
- Each UB test gets a **safe twin** under `typeerr/` where one exists. The
  `unsafe` version must be caught by the interpreter (ADR-7); the safe
  version must be rejected by the checker (ADR-4).

**Initial triage** (MiniRust `d55ab41`): 40 bapak tests, drawn from 34
upstream files. The rest are skipped: alignment and layout, pointer
provenance, unwinding, traits and closures, slices, statics, validity
invariants, and the 48 Tree Borrows tests. Division tests are deferred
(open question 6).

**Consequences.**

- ~~These tests are placeholders until M0.~~ Since M1 they are the passing
  and UB corpus, written in core λRust (ADR-20). They become the M4
  differential corpus, and `typeerr/` the negative typing corpus for M2.
- Agreeing with MiniRust is evidence, not ground truth. Where MiniRust and
  the lambda-rust Coq semantics disagree (for example, which mixed
  atomic/non-atomic accesses count as races), the spec wins (ADR-2, ADR-16).

### ADR-16: A pinned, transcribed spec is the authority for core λRust

**Context.** ADR-2 said "follow the Coq development" without pinning a
version, and named a host (`gitlab.mpi-sws.org`) that this project does not
use. An unpinned authority cannot be cited, so a reviewer could not check
whether an interpreter rule matches it.

**Decision.**

- The normative source for core λRust is
  [`docs/lambda-rust-spec.md`](docs/lambda-rust-spec.md). It transcribes
  `theories/lang/lang.v` and `theories/lang/races.v` from
  <https://github.com/lambdaxymox/LambdaRust-coq> at commit `4b96b6d`
  (2022-05-17), with the development's BSD licence notice.
- Each rule is quoted **verbatim** under a `file:line@commit` citation. The
  file is generated by [`docs/genspec.py`](docs/genspec.py) from a checkout,
  so a quotation cannot drift from its line range. Prose readings are
  convenience only; the quoted Coq is the spec.
- `dewert99/rust-horn-belt` (`af47b28`) was used **only** to cross-check. It
  agrees on every transcribed rule. Its extensions (`MultOp`, `NdInt`, a longer
  `Endlft`, `Share`) are **not** adopted. The cross-check is recorded in the
  spec's Appendix C.
- Every interpreter rule cites the spec rule it implements
  (`// spec: <RuleName>, lang.v:a-b@4b96b6d`). An interpreter behaviour with no
  spec citation is either a listed deviation (§4) or a bug.
- `notation.v` (concrete syntax) and `lib/*.v` (example programs) from the
  same commit are quoted as **non-normative** appendices. They fix the concrete
  syntax (ADR-17) and the M0/M1 example corpus.
- The thread-pool semantics and the definition of "safe" come from Iris's
  `language` construction, which `lang.v` instantiates. The spec restates them
  in §7 and marks them as imported.

**Consequences.**

- Answers open question 1: follow the Coq development, at this commit.
- Where MiniRust (ADR-15) or the porting notes disagree with the spec, the
  spec wins. The test says so in its header.
- Moving to a newer lambda-rust commit means re-running `genspec.py`,
  reviewing the diff, and re-checking every citation.

### ADR-17: Core λRust concrete syntax and program linking (M0)

**Context.** M0 needs a concrete syntax for core λRust. The spec fixes the
abstract syntax only. The Coq development writes programs with the notations
of `notation.v` (spec Appendix A), as Gallina `Definition`s.

**Decision.**

- **Syntax = Coq notation.** The core parser accepts the notations of
  `notation.v@4b96b6d` as written in `theories/lang/lib/*.v`: `rec:`, `λ:`,
  `let:`, `;;`, `if:`, `case:`, `!`, `!ˢᶜ`, `<-`, `<-ˢᶜ`, `+ₗ`, `≤`, `<`, `=`,
  `CAS`, `Alloc`, `Free`, `Fork`, `#n`, `#(-n)`, `#true`, `#false`, `#☠`,
  `Skip`, `Newlft`, `Endlft`, `fn:`, `fnrec:`, `letcont:`, `letcall:`,
  `call:`. The six library files of spec Appendix B parse **verbatim**, except
  for one location literal (`#((42%positive, 1337):loc)` → `#loc(42, 1337)`).
  That is the M0 round-trip corpus (`tests/lambda_rust/`).
- **ASCII spellings**: `fun:` for `λ:`, `!sc`, `<-sc`, `+l`, `<=`, `->`,
  `poison` for `☠`, and `_` for `<>`. The printer always emits the Unicode
  form. Caveat: `+l` is an operator only when not followed by an identifier
  character, so `a +len` is `a + len`. Write `+ₗ` or put a space after `+l`.
- **Variables** may be quoted as in Coq (`"x"`) or bare (`x`). Both denote
  `Var x`. The printer quotes them, so output can be pasted back into Coq.
- **Derived forms are expanded while parsing** (spec §8, `notation.v`), so the
  AST is exactly the spec's `expr`. The printer re-sugars `λ:`, `let:`, `;;`
  and two-branch `Case` as `if:`. `e1 < e2` is `e1 + #1 ≤ e2`
  (`notation.v:38`) and prints as such.
- **`Na2Ord` has no source syntax.** It only arises during execution
  (spec §6.3-6.4). Error messages print it as `!ᴺᵃ²` / `<-ᴺᵃ²`, which do not
  parse.
- **Intrinsics** (ADR-10, D3) are the reserved identifiers `__read_byte`,
  `__write_byte`, `__exit`, `__abort`, parsed as a value form
  `Expr::Intrinsic`.
- **Programs.** A file is a sequence of items:
  `Definition name : val := e.` and `Require Import lib.` A definition is a
  meta-level constant, as in Coq. It must be a **closed value** (spec
  `to_val`, `lang.v:79-85`), and later items refer to it by name. Linking
  unfolds each name by the spec's substitution. The program run is
  `main []`. Duplicate names are an error.
- **Libraries** are built into the binary (`include_str!`, ADR-13): today
  only `prelude` (ADR-18).
- The toy grammar (`ast.rs`, `token.rs`, old `lexer.rs`/`parser.rs`) is
  deleted, as §1.3 planned. Its cursor and Pratt-loop style carried over.

**Consequences.** `bapak fmt` output can be diffed against the Coq sources.
The surface language (M3) will need its own grammar. Core syntax stays the
`unsafe`-block language of ADR-6.

### ADR-18: A built-in core prelude until `std` exists

**Context.** The MiniRust ports and the M1 examples need to print integers
and booleans, assert, multiply, and do atomic read-modify-write. λRust has no
`*`, no division, and a CAS that returns a bool. `std` is milestone M5 and
will be written in surface bapak.

**Decision.** `lib/prelude.bpk` is a core-λRust library, built into the
binary and loaded with `Require Import prelude.`. Its contents are:

- `print_int`, `print_bool`, `print_newline`, built on `__write_byte`. They
  print one value per line, like MiniRust's `print`. Printing needs no
  division: digits come from repeated subtraction of powers of ten (`times10`
  is three additions). `print_int` of `i64::MIN` traps (D1).
- `assert` (`__abort` on false), `not`, `neg`, `abs`.
- `mul` as a tail-recursive repeated addition over the operand of smaller
  magnitude. This is **not** a new `bin_op`. RustHornBelt's `MultOp` was
  rejected (ADR-16).
- `fetch_add`, `fetch_sub` and `compare_exchange`, which return the old value,
  as CAS loops in the style of spec B.6's `clone_arc`.
- The spec's own libraries, copied with citations: `new`/`delete` (B.3; the
  location literal re-spelled), the spin lock (B.4), and
  `spawn`/`finish`/`join` (B.5).

These names are reserved: a program that defines one gets a duplicate
definition error.

**Consequences.** The prelude is trusted code with no proofs. It becomes
dead weight once M5 `std` exists, and M5 should replace it rather than grow
it. Output-heavy tests run thousands of interpreter steps per printed digit,
which is acceptable for the corpus.

### ADR-19: The reference interpreter follows the spec rule by rule (M1)

**Context.** ADR-7 asks for a UB-checking interpreter. ADR-16 makes the spec
the authority. Several points are left open by the spec, or by its being a
relation rather than a program.

**Decision.**

- **Shape.** A substitution-based small-step interpreter that is a direct
  transcription of the spec. `interp/step.rs` has one function per group of
  head rules, and every branch names its rule and `lang.v` lines. Evaluation
  contexts are found by walking from the root on every step. Substitution
  shares unchanged subtrees. There is no environment machine and no
  optimisation that would make the correspondence harder to check.
- **Values.** `Rec` is treated as a value without re-checking closedness.
  Linking checks closedness once (ADR-17), and `subst_is_closed`
  (`lang.v:511-512`) preserves it.
- **Integers** are `i64`, and `+`, `-` and `+ₗ` trap on overflow (D1; `+ₗ`
  added to D1's scope). This answers **open question 2**: no bignums. The
  interpreter matches the planned C backend, and a D1 trap is reported as a
  trap, never as UB.
- **Allocation** picks offset 0 of a never-used block number. This is one of
  the locations `AllocS` allows (`alloc_fresh`, `lang.v:448-456`). Block
  numbers are not reused, so a stale pointer cannot alias a new block.
- **`lit_eq` non-determinism.** With an unallocated location the spec allows
  two distinct locations to compare equal. bapak always gives the structural
  answer, which is always among the allowed ones. This refines the spec and
  never reports a result the spec forbids.
- **Scheduling.** A seeded SplitMix64 picks a runnable thread uniformly at
  every step (ADR-11). The run ends when the main thread is a value. Other
  threads are abandoned, which the spec does not count as UB (§7).
  `__exit n` ends the whole program at once.
- **UB = stuck.** A thread with no step ends the run as UB. Its kind tag
  explains the failure and is computed from extra block bookkeeping (live or
  freed, and size) that never affects stepping:
  - `use-after-free`: access to a freed block;
  - `out-of-bounds`: access outside a live block, or to a block that was
    never allocated (e.g. `new [#0]`'s `#loc(42, 1337)`);
  - `poison`: poison used as an operand, a callee, a scrutinee or a pointer;
  - `bad-free`: `Free` with the wrong size, not at the block start, of a
    non-location, or a double free;
  - `data-race`: a lock-state conflict (§3) or a racing pair (below);
  - `stuck` (**new tag**): every other stuck term, such as wrong arity,
    `case` out of range, arithmetic on a location, or comparing a location
    with a non-zero integer.
- **Race detection.** Before each step, every thread's next access is
  computed with `next_access_head` (`races.v:10-27`), and the pool is checked
  against `nonracing_threadpool` (`races.v:62-71`). A violation is reported as
  `data-race`. This is sound by `safe_nonracing` (`races.v:187-190`): a
  racing reachable state implies a stuck state is reachable. It also catches
  races the schedule did not happen to turn into a stuck step. Detection is
  still probabilistic over schedules, so race tests try many seeds.
- **Intrinsics (D3).** `__write_byte [n]` needs `0 ≤ n ≤ 255` (otherwise it
  is stuck) and returns `☠`. `__read_byte []` returns `-1` at end of input.
  The CLI reads stdin lazily. `__abort []` is a trap. Arity is checked like
  `BetaS`.
- **Limits** (D6, not semantics): a step budget (`--fuel`, default 20 M), an
  `Alloc` cap of 2²⁴ cells, and a 512 MiB interpreter stack for deep
  evaluation contexts.

**Consequences.** The interpreter is slow (each step walks the context), but
each rule can be checked against the spec by reading one function.
`tests/interp_rules.rs` has a test per rule, and one for the §9.2 race table.

### ADR-20: The MiniRust tests are ported to core λRust (M1)

**Context.** ADR-15 planned to write the ports "once the M0 grammar exists".
It assumed surface bapak, which is M3. Most porting notes were written
against that future surface language (`fn`, `&mut`, `std`).

**Decision.**

- **Port now, in core λRust.** Every `pass/`, `trap/` and `ub/` test is
  written in the core syntax (ADR-17) with the prelude (ADR-18). Ported files
  say `layer: core`. When the surface language exists, surface versions can
  be added next to them. The core versions stay as the interpreter's corpus.
- **The `.bpk` extension and file names are kept,** so `INDEX.md` links and
  re-sync diffs keep working. The `layer:` header says which frontend reads
  the file. The code sits between the porting notes and the upstream quote.
- **The spec wins** over both MiniRust and the original porting notes. Each
  disagreement is labelled `SPEC DIFFERS FROM MINIRUST` in the test:
  `pass/compare_exchange` (CAS returns a bool, so the expected stdout
  changes to `1 1 1 0`), `ub/dangling_ref_read` (a dangling reference is not
  UB; reading through it is), `ub/out_of_bounds` (`+ₗ` never fails; the
  access does), and `ub/poison_use` (loading poison is fine; using it is not).
  The overflow traps say they follow **deviation D1** rather than the spec,
  under which ℤ never overflows. These are the only tests whose outcome is not
  the spec's.
- **Porting-note corrections** where a note did not fit the spec:
  `pass/i64`, `pass/calls` and `pass/ops` use the prelude's `mul`, because
  λRust has no `*`. The `i64` note said "direct port", and `x + x` would also
  work, but `mul` keeps the upstream shape. `ub/negative_index` uses two int
  cells, because `[(); 2]` has size 0 and `Alloc #0` is itself stuck.
  `pass/spawn` passes `&()` as the spec's `new [#0]` (B.3).
  `pass/trivial_generic` passes `()` as `#☠`. `pass/arbitrary_order` puts
  upstream's globals in cells allocated by `main`.
- **`ub/data_race` is split** into one file per racing pair. One program
  stops at its first race, so a combined file would test only one pair
  reliably.
- **`pass/ops` keeps more of upstream** than its note said: the trailing
  int and bool comparison asserts are expressible, so they are included.
  `cmp`, `checked_*` and `overflowing_*` are dropped.
- **Seeds.** A concurrent test sets `seeds:` (20-200). For `ub`, at least one
  seed must hit the expected kind, and every other seed must finish
  normally. The five racing pairs are each detected on about 35% of seeds,
  so 200 seeds leaves a wide margin, and the seeds are deterministic. For
  `pass`, every seed must agree. For `pass-nondet`, `.stdout` lists the
  alternatives, separated by `--- or ---`.
- **`typeerr/` stays placeholder** until M2. The harness fails if any other
  test is still a placeholder. A mutation check (wrong stdout, a UB test
  made safe, too few seeds) was run by hand to confirm the harness fails.

---

## 4. Known deviations from λRust

| ID | Deviation | Reason | Mitigation |
|----|-----------|--------|------------|
| D1 | `int` is 64-bit and `+`, `-`, `+ₗ` trap on overflow, not ℤ | Machine efficiency, C backend | Interpreter traps identically, so the semantics stay consistent (ADR-19) |
| D2 | Poison reads are UB in the interpreter but read zero in compiled C | Compiled C has no shadow memory | Differential tests run under the interpreter first |
| D3 | Intrinsics (ADR-10) have no λRust semantics | λRust has no I/O | Each intrinsic is opaque and the type checker treats it as an extern `fn` |
| D4 | No codegen for `fork`/`CAS`/SC (ADR-11) | Scope | Clear compile-time error |
| D5 | Surface templates are not λRust terms | λRust type polymorphism is meta-level | Monomorphized output is plain λRust (ADR-5) |
| D6 | Interpreter resource limits: step budget, `Alloc` ≤ 2²⁴ cells | A reference interpreter must terminate | Reported as `out of fuel` / `resource-limit`, never as UB or a pass (ADR-19) |

---

## 5. Milestones

| M | Deliverable | Exit criterion |
|---|-------------|----------------|
| M0 | Replace the toy grammar with core λRust: AST, parser, pretty-printer | The paper's example programs round-trip through parse and print |
| M1 | Core interpreter with UB checks | Paper examples run; known-UB programs are rejected, including `tests/minirust/ub` |
| M2 | Typed λRust AST and checker | Positive and negative typing corpus passes (moves, borrows, `endlft`, blocked paths) |
| M3 | Surface language and desugaring | Small programs (lists, trees, `Vec<int>`) check and run |
| M4 | Block IR and C backend, plus `runtime.c` | Interpreter and compiled output agree on the whole corpus |
| M5 | `std` in `unsafe` bapak: `Vec<T>`, `Box<T>`, byte buffers, formatting | Enough to write a lexer in bapak |
| M6 | stage1 compiler in bapak | `stage2.c == stage3.c` |

---

## 6. Open questions

1. ~~**Paper or Coq syntax?**~~ *Resolved by ADR-16:* follow the Coq
   development at `4b96b6d`, as transcribed in `docs/lambda-rust-spec.md`.
2. ~~**Unbounded `int`?**~~ *Resolved by ADR-19:* the interpreter matches the
   C backend (`i64`, trapping).
3. **`letcont` annotation burden.** Is local inference of continuation
   parameter types acceptable, or does it break the "checker = paper rules"
   correspondence (ADR-4)?
4. **Aliasing models.** Should the interpreter optionally check Stacked
   Borrows or Tree Borrows, given that λRust itself has no such
   operational aliasing UB?
5. **Relationship to MiniRust.** Beyond borrowing its tests (ADR-15), is
   MiniRust worth tracking as a later, closer-to-Rust target, or is it out of
   scope for this project?
6. **Division.** λRust has only `+ - ≤ ==`. Should bapak add `/` and `%`
   (trapping on zero), which would un-defer MiniRust's division tests?

---

## References

- R. Jung, J.-H. Jourdan, R. Krebbers, D. Dreyer. *RustBelt: Securing the
  Foundations of the Rust Programming Language.* POPL 2018.
- R. Jung. *Understanding and Evolving the Rust Programming Language.* PhD
  thesis, Saarland University, 2020.
- Coq development of λRust, as pinned for bapak:
  <https://github.com/lambdaxymox/LambdaRust-coq> at `4b96b6d`, transcribed in
  [`docs/lambda-rust-spec.md`](docs/lambda-rust-spec.md) (ADR-16). Cross-checked
  against <https://github.com/dewert99/rust-horn-belt> at `af47b28`.
- H.-H. Dang, J.-H. Jourdan, J.-O. Kaiser, D. Dreyer. *RustBelt Meets Relaxed
  Memory.* POPL 2020.
- R. Jung, H.-H. Dang, J. Kang, D. Dreyer. *Stacked Borrows: An Aliasing
  Model for Rust.* POPL 2020.
- MiniRust: <https://github.com/minirust/minirust>
