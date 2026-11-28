#!/usr/bin/env python3
"""Generate bapak/docs/lambda-rust-spec.md from a LambdaRust-coq checkout.

Every quoted block is taken verbatim from the cited line range, so the
citations cannot drift from the text.  Usage:
    genspec.py <LambdaRust-coq dir> <rust-horn-belt dir> <out.md>
"""
import sys, pathlib

root = pathlib.Path(sys.argv[1])
rhb = pathlib.Path(sys.argv[2])
out = pathlib.Path(sys.argv[3])
COMMIT = "4b96b6d"
FULL = "4b96b6dece1564263d7620f1d5df80ead3b9cdc3"

files = {}
def lines(rel):
    if rel not in files:
        files[rel] = (root / rel).read_text(encoding="utf-8").split("\n")
    return files[rel]

def short(rel):
    return rel.split("/")[-1] if rel.startswith("theories/lang/") and "/lib/" not in rel else rel.replace("theories/lang/", "")

def cite(rel, a, b=None):
    b = b or a
    name = short(rel)
    rng = f"{a}" if a == b else f"{a}-{b}"
    return f"`{name}:{rng}@{COMMIT}`"

def quote(rel, a, b):
    body = "\n".join(lines(rel)[a - 1:b])
    return f"{cite(rel, a, b)}\n\n```coq\n{body}\n```\n"

L = "theories/lang/lang.v"
R = "theories/lang/races.v"
N = "theories/lang/notation.v"

parts = []
P = parts.append

license_text = (root / "LICENSE").read_text(encoding="utf-8").rstrip()

P(f"""# λRust: operational semantics (bapak's normative spec)

This file transcribes the untyped λRust language from the lambda-rust Coq
development. **It is the normative source for bapak's core language and
interpreter.** Where this file and anything else (the ADR, the RustBelt paper,
MiniRust, comments in code) disagree, this file wins, and the other text gets
fixed.

| | |
|---|---|
| Source repository | <https://github.com/lambdaxymox/LambdaRust-coq> |
| Commit | `{FULL}` (`{COMMIT}`, 2022-05-17, "make license machine-readable") |
| Files transcribed | `theories/lang/lang.v` (647 lines), `theories/lang/races.v` (308 lines) |
| Also quoted (non-normative) | `theories/lang/notation.v` (Appendix A), `theories/lang/lib/*.v` (Appendix B) |
| Cross-checked against | <https://github.com/dewert99/rust-horn-belt> at `af47b28` (Appendix C) |

## How to cite

A citation has the form `file:line@commit` or `file:first-last@commit`, for
example {cite(L, 238)}. File names are relative to `theories/lang/`. Every rule
below gives its citation, then the Coq text **verbatim** from that range, then
a short informal reading. The informal reading is a convenience. If it differs
from the Coq text, the Coq text is the spec.

Code in bapak that implements a rule cites it with the rule's name and its
citation, for example `// spec: ReadNa1S, lang.v:250-255@{COMMIT}`.

## Licence

The quoted Coq text is from the lambda-rust development and is redistributed
under its licence, reproduced here in full as the licence requires
(`LICENSE@{COMMIT}`):

```text
{license_text}
```

---

## 1. Syntax

### 1.1 Locations

{quote(L, 9, 10)}
A location is a pair of a block identifier (a positive number) and an integer
offset into that block.

### 1.2 Literals, binary operators, access orders

{quote(L, 17, 22)}
- `base_lit`: a basic value is poison (`☠`), a location, or an integer. The
  integers are the mathematical integers ℤ ({cite(L, 6)} opens `Z_scope`).
  Booleans are not a separate literal; see `lit_of_bool` (§5.1).
- `bin_op`: `+`, `-`, `≤`, `=` and pointer offset `+ₗ`. There is **no**
  multiplication, division, remainder or bitwise operation.
- `order`: `ScOrd` is a sequentially consistent (atomic) access. `Na1Ord` and
  `Na2Ord` are the first and second half of a non-atomic access (§6.3, §6.4).
  Source programs only write `ScOrd` and `Na1Ord`; `Na2Ord` arises during
  execution.

### 1.3 Expressions

{quote(L, 32, 44)}
`binder` is stdpp's type of binders: either `BAnon` (written `<>`) or
`BNamed x` for a string `x`. `Rec f xl e` is a recursive function with self
binder `f` and parameters `xl`. `Case e el` selects branch `el[i]` for integer
`i`. There are no `if`, `let` or sequencing forms in the core syntax; they are
derived (§8).

### 1.4 Closedness

{quote(L, 49, 61)}
`f :b: xl +b+ X` is `X` extended with the named binders among `f` and `xl`.

### 1.5 Values

{quote(L, 67, 85)}
A value is a literal or a **closed** recursive function. `to_val` decides
whether an expression is (syntactically) a value; a `Rec` whose body is not
closed under its binders is not a value.

---

## 2. Substitution

{quote(L, 128, 153)}
Substitution is capture-naive: it stops at a `Rec` that rebinds `x`, and
otherwise goes under binders. This is sound because only closed values are ever
substituted (`subst_l` is applied to values in `BetaS`, §6.2). `subst_l`
substitutes a list of binders by a list of expressions and returns `None` when
the lengths differ.

Two lemmas bapak relies on:

{quote(L, 502, 503)}
{quote(L, 511, 512)}
So substituting into a closed expression is the identity, and substituting a
closed expression keeps a term closed.

---

## 3. State

{quote(L, 87, 90)}
The heap maps each allocated location to a lock state and a value. The lock
state tracks in-progress non-atomic accesses: `RSt n` means `n` non-atomic reads
are in progress (and no write); `WSt` means a non-atomic write is in progress.
A location absent from the map is unallocated (never allocated, or freed).

---

## 4. Evaluation contexts

{quote(L, 92, 125)}
Reading off the contexts, evaluation is **left to right** and call-by-value:

| Form | Evaluated first … then … |
|---|---|
| `BinOp op e1 e2` | `e1`, then `e2` |
| `App e el` | the function `e`, then the arguments left to right |
| `Read o e` | `e` |
| `Write o e1 e2` | `e1` (the location), then `e2` (the value) |
| `CAS e0 e1 e2` | `e0`, then `e1`, then `e2` |
| `Alloc e` | `e` |
| `Free e1 e2` | `e1` (the size), then `e2` (the location) |
| `Case e el` | only the scrutinee `e`; branches are not evaluated |
| `Fork e` | nothing: `e` is not evaluated in the forking thread |
| `Rec f xl e` | nothing: function bodies are not evaluated |

The language is an Iris `EctxiLanguage` built from `of_val`, `to_val`,
`fill_item` and `head_step` ({cite(L, 617, 624)}). The thread-pool semantics in
§7 comes from that Iris construction.

---

## 5. Auxiliary definitions

### 5.1 Booleans

{quote(L, 168, 175)}
`true` is the integer `1` and `false` is `0`. The comment at
{cite(L, 169, 170)} is a design invariant: **poison is stuck when used for
anything except being read from or written to memory.**

### 5.2 Location offset

{quote(L, 177, 180)}
Offsetting changes only the offset component, never the block, and never
fails. It does not check bounds.

### 5.3 Allocating and freeing cells

{quote(L, 182, 192)}
`init_mem l n` adds `n` consecutive cells starting at `l`, each with lock state
`RSt 0` and value `☠`. `free_mem l n` removes `n` consecutive cells.

### 5.4 Literal equality and disequality

{quote(L, 194, 220)}
- Two equal integers or two equal locations are `lit_eq`.
- **If either location is unallocated**, two locations may be `lit_eq` even if
  they differ. They are then possibly both `lit_eq` and `lit_neq`, so
  comparison is non-deterministic.
- A location is `lit_neq` to the integer `0` (the null check).
- **Poison is neither `lit_eq` nor `lit_neq` to anything**, and a location is
  neither to a non-zero integer. Comparing them is stuck.

### 5.5 Binary operators

{quote(L, 222, 234)}
`+`, `-`, `≤` take two integers. `=` takes any two literals related by
`lit_eq` (result `1`) or `lit_neq` (result `0`). `+ₗ` takes a location and an
integer. Any other combination is stuck. Note that `bin_op_eval` is a relation:
`=` on unallocated locations can have both results.

### 5.6 The stuck term

{quote(L, 236, 236)}
Applying the integer `0` to no arguments has no reduction. `CasStuckS` (§6.5)
steps to this term to make a racing CAS stuck.

{quote(L, 627, 634)}

---

## 6. Head reduction

{quote(L, 238, 238)}
`head_step e σ κ e' σ' efs`: expression `e` in state `σ` steps to `e'` in
state `σ'` and spawns the threads `efs`. There are no observations (`κ` is
always `[]`). The rules follow. **An expression that is not a value and has no
head step in any evaluation context is stuck; a reachable stuck thread is
undefined behaviour** (§7).

### 6.1 `BinOpS`

{quote(L, 239, 241)}
### 6.2 `BetaS`

{quote(L, 242, 246)}
A call steps when the function is a `Rec` and all arguments are values. The
self binder `f` is replaced by the function itself and the parameters by the
arguments. If the number of arguments differs from the number of parameters,
`subst_l` is `None` and the call is stuck.

### 6.3 Reads

{quote(L, 247, 261)}
- `ReadScS`: an atomic read succeeds when no non-atomic write is in progress
  (`RSt n`, any `n`). It returns the value and leaves the state unchanged.
- `ReadNa1S`: a non-atomic read starts by incrementing the reader count, and
  becomes `Read Na2Ord`.
- `ReadNa2S`: it completes by decrementing the count and returning the value
  **as of the completion**.
- A read of an unallocated location, or a read while `WSt` is set, is stuck.
- Reading poison is fine: the result is the value `☠`.

### 6.4 Writes

{quote(L, 262, 282)}
- `WriteScS`: an atomic write needs `RSt 0` (no non-atomic access in progress
  at all) and returns `☠`.
- `WriteNa1S`: a non-atomic write starts by setting `WSt` (requires `RSt 0`),
  and becomes `Write Na2Ord`.
- `WriteNa2S`: it completes by storing the value, resetting to `RSt 0`, and
  returning `☠`.
- The value being written must already be a value. A write to an unallocated
  location or during any other non-atomic access is stuck.

### 6.5 Compare-and-swap

{quote(L, 283, 317)}
`CAS l e1 e2` compares the cell at `l` with `e1`; both `e1` and `e2` must be
literals (`LitV`), and the cell must hold a literal.
- `CasFailS`: if the cell is `lit_neq` to `e1`, the result is `false`
  (integer `0`) and memory is unchanged. Allowed during non-atomic reads (any
  `RSt n`).
- `CasSucS`: if the cell is `lit_eq` to `e1` and there is no non-atomic access
  in progress (`RSt 0`), the cell is set to `e2` and the result is `true`
  (integer `1`).
- `CasStuckS`: if the cell is `lit_eq` to `e1` and non-atomic reads are in
  progress (`RSt n`, `n > 0`), the CAS can step to the stuck term: UB.
- With `WSt`, no rule applies: stuck.
- A CAS involving poison, or a function value, has no `lit_eq`/`lit_neq`
  derivation and is stuck.

### 6.6 Allocation

{quote(L, 318, 324)}
`Alloc n` for `n > 0` picks **any** location `l` such that no cell
`l +ₗ m` (any `m`) is allocated, i.e. a fresh block, and initialises `n` poison
cells at `l … l +ₗ (n-1)`. `Alloc n` with `n ≤ 0` is stuck. The development
proves that a fresh block at offset 0 is always available:

{quote(L, 434, 437)}
{quote(L, 448, 456)}
### 6.7 Deallocation

{quote(L, 325, 331)}
`Free n l` for `n > 0` requires that the allocated cells of the form `l +ₗ m`
are **exactly** those with `0 ≤ m < n`: `l` is the start of the block and `n`
its exact size. It removes them and returns `☠`. Freeing with the wrong size,
from the middle of a block, an unallocated location, or a non-location, is
stuck.

### 6.8 `CaseS`

{quote(L, 332, 335)}
`Case i el` with `0 ≤ i < length el` steps to branch `i`. A negative or
out-of-range index, or a non-integer scrutinee (including poison and
locations), is stuck.

### 6.9 `ForkS`

{quote(L, 336, 337)}
`Fork e` returns `☠` and spawns `e` as a new thread.

---

## 7. Thread pools and undefined behaviour

λRust is an Iris `language` (`lang.v:1` imports `language`, `ectx_language`,
`ectxi_language`; the instance is {cite(L, 617, 624)}). The thread-pool
semantics comes from that Iris construction, not from `lang.v` or `races.v`
themselves. Restated for bapak:

- A configuration is a list of threads (expressions) and a state `σ`.
- A step picks **any** thread `e = K[e₀]`, where `K` is a stack of `fill_item`
  contexts (§4) and `e₀` has a head step `e₀, σ → e₀', σ', efs`. The thread
  becomes `K[e₀']`, the state becomes `σ'`, and the threads `efs` are appended
  to the pool.
- A program `e` with initial state `σ` is **safe** (Iris
  `adequate NotStuck`) when, in every configuration reachable from `([e], σ)`,
  every thread is either a value or can step. A reachable thread that is
  neither is **undefined behaviour**.

The scheduler is unconstrained: any thread can step at any time. A
non-terminating program, or a program that leaves other threads running when
the main thread becomes a value, is not UB.

---

## 8. Derived forms

{quote(L, 636, 647)}
- `λ: xl, e` is `rec: <> xl := e`.
- `let: x := e1 in e2` is an immediately applied λ; `e1 ;; e2` is a `let`
  with an anonymous binder.
- `if: e0 then e1 else e2` is `Case e0 [e2; e1]`: the **else** branch comes
  first, because `false` is `0`.
- `Newlft` is `#☠` and `Endlft` is `Skip` (`#☠ ;; #☠`). Lifetimes have no
  operational meaning beyond these placeholder steps.

---

## 9. Data races

### 9.1 Next access

{quote(R, 6, 27)}
`next_access_head e σ (k, o) l`: the head redex `e` is about to perform an
access of kind `k` (read, write or free) with order `o` at location `l`.
- Every `Read` and every `Write` (with a value to write) accesses its location
  with its own order.
- A CAS that would fail is an SC read; a CAS that would succeed is an SC write.
- `Free n l` is a non-atomic (`Na2Ord`) free of every cell `l +ₗ i`,
  `0 ≤ i < n`.

The comment at {cite(R, 8, 9)} records that this definition must be kept in
sync with `head_step`. The sanity checks at {cite(R, 29, 51)} prove that every
reducible `Read`, `Write`, `CAS` and `Free` has a next access.

### 9.2 Racing accesses

{quote(R, 53, 71)}
Two accesses to the same location from two different threads do **not** race
exactly when:
- both are SC (`ScOrd`), whatever their kinds; or
- both are reads, whatever their orders.

Every other pair races: any write or free together with a non-atomic access,
and any non-atomic write together with anything. In particular, an SC read
and a non-atomic write race, an SC write and a non-atomic read race, and a
free races with every other access.

| | SC read | SC write | Na read | Na write | free |
|---|---|---|---|---|---|
| **SC read** | ok | ok | ok | race | race |
| **SC write** | ok | ok | race | race | race |
| **Na read** | ok | race | ok | race | race |
| **Na write** | race | race | race | race | race |
| **free** | race | race | race | race | race |

`nonracing_threadpool el σ` holds when no two threads in the pool are about to
make racing accesses to the same location.

### 9.3 Safety implies race freedom

{quote(R, 84, 93)}
{quote(R, 187, 190)}
{quote(R, 299, 302)}
`safe_nonracing`: if every configuration reachable from `(el, σ)` has no stuck
threads, then `(el, σ)` itself is non-racing. `adequate_nonracing`: every
configuration reachable from a safe program is non-racing.

Contrapositive, which is how bapak uses it: **if a reachable configuration has
two threads about to make racing accesses, the program is not safe**: some
schedule from there reaches a stuck thread. Reporting such a configuration as
a data race is therefore sound: it reports UB only for programs that have UB
under §7. The operational mechanism behind it is the lock state of §3. For
example, a non-atomic read in progress (`RSt 1`) makes a concurrent write stuck
(`WriteNa1S` and `WriteScS` need `RSt 0`).

---

## Appendix A: concrete notation (non-normative)

The notations used to write λRust programs in the Coq development, which
bapak's core syntax follows (ADR-16). This appendix is quoted for reference.
It defines no semantics: each notation unfolds to the syntax of §1 and §8.

{quote(N, 1, 105)}
---

## Appendix B: example programs (non-normative)

The λRust library code in the development, quoted verbatim. bapak uses these
as its M0 round-trip corpus and M1 run corpus
(`bapak/tests/lambda_rust/`).

### B.1 `swap`

{quote("theories/lang/lib/swap.v", 5, 11)}
### B.2 `memcpy`

{quote("theories/lang/lib/memcpy.v", 5, 9)}
### B.3 `new` and `delete`

{quote("theories/lang/lib/new_delete.v", 5, 13)}
`new` returns the dangling location `(42, 1337)` for size 0, since `Alloc 0`
is stuck (§6.6).

### B.4 Spin lock

{quote("theories/lang/lib/lock.v", 7, 12)}
### B.5 `spawn` / `finish` / `join`

{quote("theories/lang/lib/spawn.v", 9, 28)}
### B.6 `Arc` reference counting

{quote("theories/lang/lib/arc.v", 31, 99)}
---

## Appendix C: cross-check against rust-horn-belt

`dewert99/rust-horn-belt` at `af47b28` contains a fork of the same two files.
They were compared with `diff` line by line. The semantic content of every rule
transcribed above is identical. The only differences are:

- Proof scripts and Coq/stdpp version details (`Global`, `rename select`,
  `dom` arity, `Set Default Proof Using`). These do not affect the semantics.
- RustHornBelt **extensions**, which are **not** part of this spec:
  - a `MultOp` binary operator with a `BinOpMult` rule;
  - an `NdInt` expression that steps to an arbitrary integer (`NdIntS`);
  - `Endlft` defined as three `Skip`s instead of one, and an extra `Share`
    notation (two `Skip`s).
- `stuck_term` is a `Notation` instead of a `Definition`; the term is the same.

`races.v` differs only in proof scripts.

No disagreement was found. This spec follows `{COMMIT}` throughout.
""")

out.write_text("\n".join(parts), encoding="utf-8")
print("wrote", out)
