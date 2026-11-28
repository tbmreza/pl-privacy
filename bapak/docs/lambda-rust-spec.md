# λRust: operational semantics (bapak's normative spec)

This file transcribes the untyped λRust language from the lambda-rust Coq
development. **It is the normative source for bapak's core language and
interpreter.** Where this file and anything else (the ADR, the RustBelt paper,
MiniRust, comments in code) disagree, this file wins, and the other text gets
fixed.

| | |
|---|---|
| Source repository | <https://github.com/lambdaxymox/LambdaRust-coq> |
| Commit | `4b96b6dece1564263d7620f1d5df80ead3b9cdc3` (`4b96b6d`, 2022-05-17, "make license machine-readable") |
| Files transcribed | `theories/lang/lang.v` (647 lines), `theories/lang/races.v` (308 lines) |
| Also quoted (non-normative) | `theories/lang/notation.v` (Appendix A), `theories/lang/lib/*.v` (Appendix B) |
| Cross-checked against | <https://github.com/dewert99/rust-horn-belt> at `af47b28` (Appendix C) |

## How to cite

A citation has the form `file:line@commit` or `file:first-last@commit`, for
example `lang.v:238@4b96b6d`. File names are relative to `theories/lang/`. Every rule
below gives its citation, then the Coq text **verbatim** from that range, then
a short informal reading. The informal reading is a convenience. If it differs
from the Coq text, the Coq text is the spec.

Code in bapak that implements a rule cites it with the rule's name and its
citation, for example `// spec: ReadNa1S, lang.v:250-255@4b96b6d`.

## Licence

The quoted Coq text is from the lambda-rust development and is redistributed
under its licence, reproduced here in full as the licence requires
(`LICENSE@4b96b6d`):

```text
All files in this development are distributed under the terms of the BSD
license, included below.

Copyright: lambdaRust developers and contributors

------------------------------------------------------------------------------

Redistribution and use in source and binary forms, with or without
modification, are permitted provided that the following conditions are met:
    * Redistributions of source code must retain the above copyright
      notice, this list of conditions and the following disclaimer.
    * Redistributions in binary form must reproduce the above copyright
      notice, this list of conditions and the following disclaimer in the
      documentation and/or other materials provided with the distribution.
    * Neither the name of the copyright holder nor the names of its contributors
      may be used to endorse or promote products derived from this software
      without specific prior written permission.

THIS SOFTWARE IS PROVIDED BY THE COPYRIGHT HOLDERS AND CONTRIBUTORS "AS IS" AND
ANY EXPRESS OR IMPLIED WARRANTIES, INCLUDING, BUT NOT LIMITED TO, THE IMPLIED
WARRANTIES OF MERCHANTABILITY AND FITNESS FOR A PARTICULAR PURPOSE ARE
DISCLAIMED. IN NO EVENT SHALL THE COPYRIGHT HOLDER OR CONTRIBUTORS BE LIABLE FOR
ANY DIRECT, INDIRECT, INCIDENTAL, SPECIAL, EXEMPLARY, OR CONSEQUENTIAL DAMAGES
(INCLUDING, BUT NOT LIMITED TO, PROCUREMENT OF SUBSTITUTE GOODS OR SERVICES;
LOSS OF USE, DATA, OR PROFITS; OR BUSINESS INTERRUPTION) HOWEVER CAUSED AND ON
ANY THEORY OF LIABILITY, WHETHER IN CONTRACT, STRICT LIABILITY, OR TORT
(INCLUDING NEGLIGENCE OR OTHERWISE) ARISING IN ANY WAY OUT OF THE USE OF THIS
SOFTWARE, EVEN IF ADVISED OF THE POSSIBILITY OF SUCH DAMAGE.
```

---

## 1. Syntax

### 1.1 Locations

`lang.v:9-10@4b96b6d`

```coq
Definition block : Set := positive.
Definition loc : Set := block * Z.
```

A location is a pair of a block identifier (a positive number) and an integer
offset into that block.

### 1.2 Literals, binary operators, access orders

`lang.v:17-22@4b96b6d`

```coq
Inductive base_lit : Set :=
| LitPoison | LitLoc (l : loc) | LitInt (n : Z).
Inductive bin_op : Set :=
| PlusOp | MinusOp | LeOp | EqOp | OffsetOp.
Inductive order : Set :=
| ScOrd | Na1Ord | Na2Ord.
```

- `base_lit`: a basic value is poison (`☠`), a location, or an integer. The
  integers are the mathematical integers ℤ (`lang.v:6@4b96b6d` opens `Z_scope`).
  Booleans are not a separate literal; see `lit_of_bool` (§5.1).
- `bin_op`: `+`, `-`, `≤`, `=` and pointer offset `+ₗ`. There is **no**
  multiplication, division, remainder or bitwise operation.
- `order`: `ScOrd` is a sequentially consistent (atomic) access. `Na1Ord` and
  `Na2Ord` are the first and second half of a non-atomic access (§6.3, §6.4).
  Source programs only write `ScOrd` and `Na1Ord`; `Na2Ord` arises during
  execution.

### 1.3 Expressions

`lang.v:32-44@4b96b6d`

```coq
Inductive expr :=
| Var (x : string)
| Lit (l : base_lit)
| Rec (f : binder) (xl : list binder) (e : expr)
| BinOp (op : bin_op) (e1 e2 : expr)
| App (e : expr) (el : list expr)
| Read (o : order) (e : expr)
| Write (o : order) (e1 e2: expr)
| CAS (e0 e1 e2 : expr)
| Alloc (e : expr)
| Free (e1 e2 : expr)
| Case (e : expr) (el : list expr)
| Fork (e : expr).
```

`binder` is stdpp's type of binders: either `BAnon` (written `<>`) or
`BNamed x` for a string `x`. `Rec f xl e` is a recursive function with self
binder `f` and parameters `xl`. `Case e el` selects branch `el[i]` for integer
`i`. There are no `if`, `let` or sequencing forms in the core syntax; they are
derived (§8).

### 1.4 Closedness

`lang.v:49-61@4b96b6d`

```coq
Fixpoint is_closed (X : list string) (e : expr) : bool :=
  match e with
  | Var x => bool_decide (x ∈ X)
  | Lit _ => true
  | Rec f xl e => is_closed (f :b: xl +b+ X) e
  | BinOp _ e1 e2 | Write _ e1 e2 | Free e1 e2 =>
    is_closed X e1 && is_closed X e2
  | App e el | Case e el => is_closed X e && forallb (is_closed X) el
  | Read _ e | Alloc e | Fork e => is_closed X e
  | CAS e0 e1 e2 => is_closed X e0 && is_closed X e1 && is_closed X e2
  end.

Class Closed (X : list string) (e : expr) := closed : is_closed X e.
```

`f :b: xl +b+ X` is `X` extended with the named binders among `f` and `xl`.

### 1.5 Values

`lang.v:67-85@4b96b6d`

```coq
Inductive val :=
| LitV (l : base_lit)
| RecV (f : binder) (xl : list binder) (e : expr) `{!Closed (f :b: xl +b+ []) e}.

Bind Scope val_scope with val.

Definition of_val (v : val) : expr :=
  match v with
  | RecV f x e => Rec f x e
  | LitV l => Lit l
  end.

Definition to_val (e : expr) : option val :=
  match e with
  | Rec f xl e =>
    if decide (Closed (f :b: xl +b+ []) e) then Some (RecV f xl e) else None
  | Lit l => Some (LitV l)
  | _ => None
  end.
```

A value is a literal or a **closed** recursive function. `to_val` decides
whether an expression is (syntactically) a value; a `Rec` whose body is not
closed under its binders is not a value.

---

## 2. Substitution

`lang.v:128-153@4b96b6d`

```coq
Fixpoint subst (x : string) (es : expr) (e : expr)  : expr :=
  match e with
  | Var y => if bool_decide (y = x) then es else Var y
  | Lit l => Lit l
  | Rec f xl e =>
    Rec f xl $ if bool_decide (BNamed x ≠ f ∧ BNamed x ∉ xl) then subst x es e else e
  | BinOp op e1 e2 => BinOp op (subst x es e1) (subst x es e2)
  | App e el => App (subst x es e) (map (subst x es) el)
  | Read o e => Read o (subst x es e)
  | Write o e1 e2 => Write o (subst x es e1) (subst x es e2)
  | CAS e0 e1 e2 => CAS (subst x es e0) (subst x es e1) (subst x es e2)
  | Alloc e => Alloc (subst x es e)
  | Free e1 e2 => Free (subst x es e1) (subst x es e2)
  | Case e el => Case (subst x es e) (map (subst x es) el)
  | Fork e => Fork (subst x es e)
  end.

Definition subst' (mx : binder) (es : expr) : expr → expr :=
  match mx with BNamed x => subst x es | BAnon => id end.

Fixpoint subst_l (xl : list binder) (esl : list expr) (e : expr) : option expr :=
  match xl, esl with
  | [], [] => Some e
  | x::xl, es::esl => subst' x es <$> subst_l xl esl e
  | _, _ => None
  end.
```

Substitution is capture-naive: it stops at a `Rec` that rebinds `x`, and
otherwise goes under binders. This is sound because only closed values are ever
substituted (`subst_l` is applied to values in `BetaS`, §6.2). `subst_l`
substitutes a list of binders by a list of expressions and returns `None` when
the lengths differ.

Two lemmas bapak relies on:

`lang.v:502-503@4b96b6d`

```coq
Lemma is_closed_nil_subst e x es : is_closed [] e → subst x es e = e.
Proof. intros. apply is_closed_subst with []; set_solver. Qed.
```

`lang.v:511-512@4b96b6d`

```coq
Lemma subst_is_closed X x es e :
  is_closed X es → is_closed (x::X) e → is_closed X (subst x es e).
```

So substituting into a closed expression is the identity, and substituting a
closed expression keeps a term closed.

---

## 3. State

`lang.v:87-90@4b96b6d`

```coq
(** The state: heaps of vals*lockstate. *)
Inductive lock_state :=
| WSt | RSt (n : nat).
Definition state := gmap loc (lock_state * val).
```

The heap maps each allocated location to a lock state and a value. The lock
state tracks in-progress non-atomic accesses: `RSt n` means `n` non-atomic reads
are in progress (and no write); `WSt` means a non-atomic write is in progress.
A location absent from the map is unallocated (never allocated, or freed).

---

## 4. Evaluation contexts

`lang.v:92-125@4b96b6d`

```coq
(** Evaluation contexts *)
Inductive ectx_item :=
| BinOpLCtx (op : bin_op) (e2 : expr)
| BinOpRCtx (op : bin_op) (v1 : val)
| AppLCtx (e2 : list expr)
| AppRCtx (v : val) (vl : list val) (el : list expr)
| ReadCtx (o : order)
| WriteLCtx (o : order) (e2 : expr)
| WriteRCtx (o : order) (v1 : val)
| CasLCtx (e1 e2: expr)
| CasMCtx (v0 : val) (e2 : expr)
| CasRCtx (v0 : val) (v1 : val)
| AllocCtx
| FreeLCtx (e2 : expr)
| FreeRCtx (v1 : val)
| CaseCtx (el : list expr).

Definition fill_item (Ki : ectx_item) (e : expr) : expr :=
  match Ki with
  | BinOpLCtx op e2 => BinOp op e e2
  | BinOpRCtx op v1 => BinOp op (of_val v1) e
  | AppLCtx e2 => App e e2
  | AppRCtx v vl el => App (of_val v) ((of_val <$> vl) ++ e :: el)
  | ReadCtx o => Read o e
  | WriteLCtx o e2 => Write o e e2
  | WriteRCtx o v1 => Write o (of_val v1) e
  | CasLCtx e1 e2 => CAS e e1 e2
  | CasMCtx v0 e2 => CAS (of_val v0) e e2
  | CasRCtx v0 v1 => CAS (of_val v0) (of_val v1) e
  | AllocCtx => Alloc e
  | FreeLCtx e2 => Free e e2
  | FreeRCtx v1 => Free (of_val v1) e
  | CaseCtx el => Case e el
  end.
```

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
`fill_item` and `head_step` (`lang.v:617-624@4b96b6d`). The thread-pool semantics in
§7 comes from that Iris construction.

---

## 5. Auxiliary definitions

### 5.1 Booleans

`lang.v:168-175@4b96b6d`

```coq
(** The stepping relation *)
(* Be careful to make sure that poison is always stuck when used for anything
   except for reading from or writing to memory! *)
Definition Z_of_bool (b : bool) : Z :=
  if b then 1 else 0.

Definition lit_of_bool (b : bool) : base_lit :=
  LitInt $ Z_of_bool b.
```

`true` is the integer `1` and `false` is `0`. The comment at
`lang.v:169-170@4b96b6d` is a design invariant: **poison is stuck when used for
anything except being read from or written to memory.**

### 5.2 Location offset

`lang.v:177-180@4b96b6d`

```coq
Definition shift_loc (l : loc) (z : Z) : loc := (l.1, l.2 + z).

Notation "l +ₗ z" := (shift_loc l%L z%Z)
  (at level 50, left associativity) : loc_scope.
```

Offsetting changes only the offset component, never the block, and never
fails. It does not check bounds.

### 5.3 Allocating and freeing cells

`lang.v:182-192@4b96b6d`

```coq
Fixpoint init_mem (l:loc) (n:nat) (σ:state) : state :=
  match n with
  | O => σ
  | S n => <[l:=(RSt 0, LitV LitPoison)]>(init_mem (l +ₗ 1) n σ)
  end.

Fixpoint free_mem (l:loc) (n:nat) (σ:state) : state :=
  match n with
  | O => σ
  | S n => delete l (free_mem (l +ₗ 1) n σ)
  end.
```

`init_mem l n` adds `n` consecutive cells starting at `l`, each with lock state
`RSt 0` and value `☠`. `free_mem l n` removes `n` consecutive cells.

### 5.4 Literal equality and disequality

`lang.v:194-220@4b96b6d`

```coq
Inductive lit_eq (σ : state) : base_lit → base_lit → Prop :=
(* No refl case for poison *)
| IntRefl z : lit_eq σ (LitInt z) (LitInt z)
| LocRefl l : lit_eq σ (LitLoc l) (LitLoc l)
(* Comparing unallocated pointers can non-deterministically say they are equal
   even if they are not.  Given that our `free` actually makes addresses
   re-usable, this may not be strictly necessary, but it is the most
   conservative choice that avoids UB (and we cannot use UB as this operation is
   possible in safe Rust).  See
   <https://internals.rust-lang.org/t/comparing-dangling-pointers/3019> for some
   more background. *)
| LocUnallocL l1 l2 :
    σ !! l1 = None →
    lit_eq σ (LitLoc l1) (LitLoc l2)
| LocUnallocR l1 l2 :
    σ !! l2 = None →
    lit_eq σ (LitLoc l1) (LitLoc l2).

Inductive lit_neq : base_lit → base_lit → Prop :=
| IntNeq z1 z2 :
    z1 ≠ z2 → lit_neq (LitInt z1) (LitInt z2)
| LocNeq l1 l2 :
    l1 ≠ l2 → lit_neq (LitLoc l1) (LitLoc l2)
| LocNeqNullR l :
    lit_neq (LitLoc l) (LitInt 0)
| LocNeqNullL l :
    lit_neq (LitInt 0) (LitLoc l).
```

- Two equal integers or two equal locations are `lit_eq`.
- **If either location is unallocated**, two locations may be `lit_eq` even if
  they differ. They are then possibly both `lit_eq` and `lit_neq`, so
  comparison is non-deterministic.
- A location is `lit_neq` to the integer `0` (the null check).
- **Poison is neither `lit_eq` nor `lit_neq` to anything**, and a location is
  neither to a non-zero integer. Comparing them is stuck.

### 5.5 Binary operators

`lang.v:222-234@4b96b6d`

```coq
Inductive bin_op_eval (σ : state) : bin_op → base_lit → base_lit → base_lit → Prop :=
| BinOpPlus z1 z2 :
    bin_op_eval σ PlusOp (LitInt z1) (LitInt z2) (LitInt (z1 + z2))
| BinOpMinus z1 z2 :
    bin_op_eval σ MinusOp (LitInt z1) (LitInt z2) (LitInt (z1 - z2))
| BinOpLe z1 z2 :
    bin_op_eval σ LeOp (LitInt z1) (LitInt z2) (lit_of_bool $ bool_decide (z1 ≤ z2))
| BinOpEqTrue l1 l2 :
    lit_eq σ l1 l2 → bin_op_eval σ EqOp l1 l2 (lit_of_bool true)
| BinOpEqFalse l1 l2 :
    lit_neq l1 l2 → bin_op_eval σ EqOp l1 l2 (lit_of_bool false)
| BinOpOffset l z :
    bin_op_eval σ OffsetOp (LitLoc l) (LitInt z) (LitLoc $ l +ₗ z).
```

`+`, `-`, `≤` take two integers. `=` takes any two literals related by
`lit_eq` (result `1`) or `lit_neq` (result `0`). `+ₗ` takes a location and an
integer. Any other combination is stuck. Note that `bin_op_eval` is a relation:
`=` on unallocated locations can have both results.

### 5.6 The stuck term

`lang.v:236@4b96b6d`

```coq
Definition stuck_term := App (Lit $ LitInt 0) [].
```

Applying the integer `0` to no arguments has no reduction. `CasStuckS` (§6.5)
steps to this term to make a racing CAS stuck.

`lang.v:627-634@4b96b6d`

```coq
Lemma stuck_irreducible K σ : irreducible (fill K stuck_term) σ.
Proof.
  apply: (irreducible_fill (K:=ectx_language.fill K)); first done.
  apply prim_head_irreducible; unfold stuck_term.
  - inversion 1.
  - apply ectxi_language_sub_redexes_are_values.
    intros [] ??; simplify_eq/=; eauto; discriminate_list.
Qed.
```


---

## 6. Head reduction

`lang.v:238@4b96b6d`

```coq
Inductive head_step : expr → state → list Empty_set → expr → state → list expr → Prop :=
```

`head_step e σ κ e' σ' efs`: expression `e` in state `σ` steps to `e'` in
state `σ'` and spawns the threads `efs`. There are no observations (`κ` is
always `[]`). The rules follow. **An expression that is not a value and has no
head step in any evaluation context is stuck; a reachable stuck thread is
undefined behaviour** (§7).

### 6.1 `BinOpS`

`lang.v:239-241@4b96b6d`

```coq
| BinOpS op l1 l2 l' σ :
    bin_op_eval σ op l1 l2 l' →
    head_step (BinOp op (Lit l1) (Lit l2)) σ [] (Lit l') σ []
```

### 6.2 `BetaS`

`lang.v:242-246@4b96b6d`

```coq
| BetaS f xl e e' el σ:
    Forall (λ ei, is_Some (to_val ei)) el →
    Closed (f :b: xl +b+ []) e →
    subst_l (f::xl) (Rec f xl e :: el) e = Some e' →
    head_step (App (Rec f xl e) el) σ [] e' σ []
```

A call steps when the function is a `Rec` and all arguments are values. The
self binder `f` is replaced by the function itself and the parameters by the
arguments. If the number of arguments differs from the number of parameters,
`subst_l` is `None` and the call is stuck.

### 6.3 Reads

`lang.v:247-261@4b96b6d`

```coq
| ReadScS l n v σ:
    σ !! l = Some (RSt n, v) →
    head_step (Read ScOrd (Lit $ LitLoc l)) σ [] (of_val v) σ []
| ReadNa1S l n v σ:
    σ !! l = Some (RSt n, v) →
    head_step (Read Na1Ord (Lit $ LitLoc l)) σ
              []
              (Read Na2Ord (Lit $ LitLoc l)) (<[l:=(RSt $ S n, v)]>σ)
              []
| ReadNa2S l n v σ:
    σ !! l = Some (RSt $ S n, v) →
    head_step (Read Na2Ord (Lit $ LitLoc l)) σ
              []
              (of_val v) (<[l:=(RSt n, v)]>σ)
              []
```

- `ReadScS`: an atomic read succeeds when no non-atomic write is in progress
  (`RSt n`, any `n`). It returns the value and leaves the state unchanged.
- `ReadNa1S`: a non-atomic read starts by incrementing the reader count, and
  becomes `Read Na2Ord`.
- `ReadNa2S`: it completes by decrementing the count and returning the value
  **as of the completion**.
- A read of an unallocated location, or a read while `WSt` is set, is stuck.
- Reading poison is fine: the result is the value `☠`.

### 6.4 Writes

`lang.v:262-282@4b96b6d`

```coq
| WriteScS l e v v' σ:
    to_val e = Some v →
    σ !! l = Some (RSt 0, v') →
    head_step (Write ScOrd (Lit $ LitLoc l) e) σ
              []
              (Lit LitPoison) (<[l:=(RSt 0, v)]>σ)
              []
| WriteNa1S l e v v' σ:
    to_val e = Some v →
    σ !! l = Some (RSt 0, v') →
    head_step (Write Na1Ord (Lit $ LitLoc l) e) σ
              []
              (Write Na2Ord (Lit $ LitLoc l) e) (<[l:=(WSt, v')]>σ)
              []
| WriteNa2S l e v v' σ:
    to_val e = Some v →
    σ !! l = Some (WSt, v') →
    head_step (Write Na2Ord (Lit $ LitLoc l) e) σ
              []
              (Lit LitPoison) (<[l:=(RSt 0, v)]>σ)
              []
```

- `WriteScS`: an atomic write needs `RSt 0` (no non-atomic access in progress
  at all) and returns `☠`.
- `WriteNa1S`: a non-atomic write starts by setting `WSt` (requires `RSt 0`),
  and becomes `Write Na2Ord`.
- `WriteNa2S`: it completes by storing the value, resetting to `RSt 0`, and
  returning `☠`.
- The value being written must already be a value. A write to an unallocated
  location or during any other non-atomic access is stuck.

### 6.5 Compare-and-swap

`lang.v:283-317@4b96b6d`

```coq
| CasFailS l n e1 lit1 e2 lit2 litl σ :
    to_val e1 = Some $ LitV lit1 → to_val e2 = Some $ LitV lit2 →
    σ !! l = Some (RSt n, LitV litl) →
    lit_neq lit1 litl →
    head_step (CAS (Lit $ LitLoc l) e1 e2) σ [] (Lit $ lit_of_bool false) σ  []
| CasSucS l e1 lit1 e2 lit2 litl σ :
    to_val e1 = Some $ LitV lit1 → to_val e2 = Some $ LitV lit2 →
    σ !! l = Some (RSt 0, LitV litl) →
    lit_eq σ lit1 litl →
    head_step (CAS (Lit $ LitLoc l) e1 e2) σ
              []
              (Lit $ lit_of_bool true) (<[l:=(RSt 0, LitV lit2)]>σ)
              []
(* A succeeding CAS has to detect concurrent non-atomic read accesses, and
   trigger UB if there is one.  In lambdaRust, succeeding and failing CAS are
   not mutually exclusive, so it could happen that a CAS can both fail (and
   hence not be stuck) but also succeed (and hence be racing with a concurrent
   non-atomic read).  In that case, we have to explicitly reduce to a stuck
   state; due to the possibility of failing CAS, we cannot rely on the current
   state being stuck like we could in a language where failing and succeeding
   CAS are mutually exclusive.

   This means that CAS is atomic (it always reducs to an irreducible
   expression), but not strongly atomic (it does not always reduce to a value).

   If there is a concurrent non-atomic write, the CAS itself is stuck: All its
   reductions are blocked.  *)
| CasStuckS l n e1 lit1 e2 lit2 litl σ :
    to_val e1 = Some $ LitV lit1 → to_val e2 = Some $ LitV lit2 →
    σ !! l = Some (RSt n, LitV litl) → 0 < n →
    lit_eq σ lit1 litl →
    head_step (CAS (Lit $ LitLoc l) e1 e2) σ
              []
              stuck_term σ
              []
```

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

`lang.v:318-324@4b96b6d`

```coq
| AllocS n l σ :
    0 < n →
    (∀ m, σ !! (l +ₗ m) = None) →
    head_step (Alloc $ Lit $ LitInt n) σ
              []
              (Lit $ LitLoc l) (init_mem l (Z.to_nat n) σ)
              []
```

`Alloc n` for `n > 0` picks **any** location `l` such that no cell
`l +ₗ m` (any `m`) is allocated, i.e. a fresh block, and initialises `n` poison
cells at `l … l +ₗ (n-1)`. `Alloc n` with `n ≤ 0` is stuck. The development
proves that a fresh block at offset 0 is always available:

`lang.v:434-437@4b96b6d`

```coq
Definition fresh_block (σ : state) : block :=
  let loclst : list loc := elements (dom σ : gset loc) in
  let blockset : gset block := foldr (λ l, ({[l.1]} ∪.)) ∅ loclst in
  fresh blockset.
```

`lang.v:448-456@4b96b6d`

```coq
Lemma alloc_fresh n σ :
  let l := (fresh_block σ, 0) in
  let init := repeat (LitV $ LitInt 0) (Z.to_nat n) in
  0 < n →
  head_step (Alloc $ Lit $ LitInt n) σ [] (Lit $ LitLoc l) (init_mem l (Z.to_nat n) σ) [].
Proof.
  intros l init Hn. apply AllocS; first done.
  - intros i. apply (is_fresh_block _ i).
Qed.
```

### 6.7 Deallocation

`lang.v:325-331@4b96b6d`

```coq
| FreeS n l σ :
    0 < n →
    (∀ m, is_Some (σ !! (l +ₗ m)) ↔ 0 ≤ m < n) →
    head_step (Free (Lit $ LitInt n) (Lit $ LitLoc l)) σ
              []
              (Lit LitPoison) (free_mem l (Z.to_nat n) σ)
              []
```

`Free n l` for `n > 0` requires that the allocated cells of the form `l +ₗ m`
are **exactly** those with `0 ≤ m < n`: `l` is the start of the block and `n`
its exact size. It removes them and returns `☠`. Freeing with the wrong size,
from the middle of a block, an unallocated location, or a non-location, is
stuck.

### 6.8 `CaseS`

`lang.v:332-335@4b96b6d`

```coq
| CaseS i el e σ :
    0 ≤ i →
    el !! (Z.to_nat i) = Some e →
    head_step (Case (Lit $ LitInt i) el) σ [] e σ []
```

`Case i el` with `0 ≤ i < length el` steps to branch `i`. A negative or
out-of-range index, or a non-integer scrutinee (including poison and
locations), is stuck.

### 6.9 `ForkS`

`lang.v:336-337@4b96b6d`

```coq
| ForkS e σ:
    head_step (Fork e) σ [] (Lit LitPoison) σ [e].
```

`Fork e` returns `☠` and spawns `e` as a new thread.

---

## 7. Thread pools and undefined behaviour

λRust is an Iris `language` (`lang.v:1` imports `language`, `ectx_language`,
`ectxi_language`; the instance is `lang.v:617-624@4b96b6d`). The thread-pool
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

`lang.v:636-647@4b96b6d`

```coq
(* Define some derived forms *)
Notation Lam xl e := (Rec BAnon xl e) (only parsing).
Notation Let x e1 e2 := (App (Lam [x] e2) [e1]) (only parsing).
Notation Seq e1 e2 := (Let BAnon e1 e2) (only parsing).
Notation LamV xl e := (RecV BAnon xl e) (only parsing).
Notation LetCtx x e2 := (AppRCtx (LamV [x] e2) [] []).
Notation SeqCtx e2 := (LetCtx BAnon e2).
Notation Skip := (Seq (Lit LitPoison) (Lit LitPoison)).
Coercion lit_of_bool : bool >-> base_lit.
Notation If e0 e1 e2 := (Case e0 (@cons expr e2 (@cons expr e1 (@nil expr)))) (only parsing).
Notation Newlft := (Lit LitPoison) (only parsing).
Notation Endlft := Skip (only parsing).
```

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

`races.v:6-27@4b96b6d`

```coq
Inductive access_kind : Type := ReadAcc | WriteAcc | FreeAcc.

(* This is a crucial definition; if we forget to sync it with head_step,
   the results proven here are worthless. *)
Inductive next_access_head : expr → state → access_kind * order → loc → Prop :=
| Access_read ord l σ :
    next_access_head (Read ord (Lit $ LitLoc l)) σ (ReadAcc, ord) l
| Access_write ord l e σ :
    is_Some (to_val e) →
    next_access_head (Write ord (Lit $ LitLoc l) e) σ (WriteAcc, ord) l
| Access_cas_fail l st e1 lit1 e2 lit2 litl σ :
    to_val e1 = Some (LitV lit1) → to_val e2 = Some (LitV lit2) →
    lit_neq lit1 litl → σ !! l = Some (st, LitV litl) →
    next_access_head (CAS (Lit $ LitLoc l) e1 e2) σ (ReadAcc, ScOrd) l
| Access_cas_suc l st e1 lit1 e2 lit2 litl σ :
    to_val e1 = Some (LitV lit1) → to_val e2 = Some (LitV lit2) →
    lit_eq σ lit1 litl → σ !! l = Some (st, LitV litl) →
    next_access_head (CAS (Lit $ LitLoc l) e1 e2) σ (WriteAcc, ScOrd) l
| Access_free n l σ i :
    0 ≤ i < n →
    next_access_head (Free (Lit $ LitInt n) (Lit $ LitLoc l))
                     σ (FreeAcc, Na2Ord) (l +ₗ i).
```

`next_access_head e σ (k, o) l`: the head redex `e` is about to perform an
access of kind `k` (read, write or free) with order `o` at location `l`.
- Every `Read` and every `Write` (with a value to write) accesses its location
  with its own order.
- A CAS that would fail is an SC read; a CAS that would succeed is an SC write.
- `Free n l` is a non-atomic (`Na2Ord`) free of every cell `l +ₗ i`,
  `0 ≤ i < n`.

The comment at `races.v:8-9@4b96b6d` records that this definition must be kept in
sync with `head_step`. The sanity checks at `races.v:29-51@4b96b6d` prove that every
reducible `Read`, `Write`, `CAS` and `Free` has a next access.

### 9.2 Racing accesses

`races.v:53-71@4b96b6d`

```coq
Definition next_access_thread (e: expr) (σ : state)
           (a : access_kind * order) (l : loc) : Prop :=
  ∃ K e', next_access_head e' σ a l ∧ e = fill K e'.

Definition next_accesses_threadpool (el: list expr) (σ : state)
           (a1 a2 : access_kind * order) (l : loc): Prop :=
  ∃ t1 e1 t2 e2 t3, el = t1 ++ e1 :: t2 ++ e2 :: t3 ∧
                    next_access_thread e1 σ a1 l ∧ next_access_thread e2 σ a2 l.

Definition nonracing_accesses (a1 a2 : access_kind * order) : Prop :=
  match a1, a2 with
  | (_, ScOrd), (_, ScOrd) => True
  | (ReadAcc, _), (ReadAcc, _) => True
  | _, _ => False
  end.

Definition nonracing_threadpool (el : list expr) (σ : state) : Prop :=
  ∀ l a1 a2, next_accesses_threadpool el σ a1 a2 l →
             nonracing_accesses a1 a2.
```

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

`races.v:84-93@4b96b6d`

```coq
Lemma next_access_head_reducible_state e σ a l :
  next_access_head e σ a l → head_reducible e σ →
  head_reduce_not_to_stuck e σ →
  match a with
  | (ReadAcc, (ScOrd | Na1Ord)) => ∃ v n, σ !! l = Some (RSt n, v)
  | (ReadAcc, Na2Ord) => ∃ v n, σ !! l = Some (RSt (S n), v)
  | (WriteAcc, (ScOrd | Na1Ord)) => ∃ v, σ !! l = Some (RSt 0, v)
  | (WriteAcc, Na2Ord) => ∃ v, σ !! l = Some (WSt, v)
  | (FreeAcc, _) => ∃ v ls, σ !! l = Some (ls, v)
  end.
```

`races.v:187-190@4b96b6d`

```coq
Theorem safe_nonracing el σ :
  (∀ el' σ' e', rtc erased_step (el, σ) (el', σ') →
                e' ∈ el' → to_val e' = None → reducible e' σ') →
  nonracing_threadpool el σ.
```

`races.v:299-302@4b96b6d`

```coq
Corollary adequate_nonracing e1 t2 σ1 σ2 φ :
  adequate NotStuck e1 σ1 φ →
  rtc erased_step ([e1], σ1) (t2, σ2) →
  nonracing_threadpool t2 σ2.
```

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

`notation.v:1-105@4b96b6d`

```coq
From lrust.lang Require Export lang.
From iris.prelude Require Import options.

Coercion LitInt : Z >-> base_lit.
Coercion LitLoc : loc >-> base_lit.

Coercion App : expr >-> Funclass.
Coercion of_val : val >-> expr.

Coercion Var : string >-> expr.

Notation "[ ]" := (@nil expr) : expr_scope.
Notation "[ x ]" := (@cons expr x%E (@nil expr)) : expr_scope.
Notation "[ x1 ; x2 ; .. ; xn ]" :=
  (@cons expr x1%E (@cons expr x2%E
        (..(@cons expr xn%E (@nil expr))..))) : expr_scope.

(* No scope for the values, does not conflict and scope is often not inferred
properly. *)
Notation "# l" := (LitV l%Z%V%L) (at level 8, format "# l").
Notation "# l" := (Lit l%Z%V%L) (at level 8, format "# l") : expr_scope.

(** Syntax inspired by Coq/Ocaml. Constructions with higher precedence come
    first. *)
Notation "'case:' e0 'of' el" := (Case e0%E el%E)
  (at level 102, e0, el at level 150) : expr_scope.
Notation "'if:' e1 'then' e2 'else' e3" := (If e1%E e2%E e3%E)
  (only parsing, at level 102, e1, e2, e3 at level 150) : expr_scope.
Notation "☠" := LitPoison : val_scope.
Notation "! e" := (Read Na1Ord e%E) (at level 9, format "! e") : expr_scope.
Notation "!ˢᶜ e" := (Read ScOrd e%E) (at level 9, format "!ˢᶜ e") : expr_scope.
Notation "e1 + e2" := (BinOp PlusOp e1%E e2%E)
  (at level 50, left associativity) : expr_scope.
Notation "e1 - e2" := (BinOp MinusOp e1%E e2%E)
  (at level 50, left associativity) : expr_scope.
Notation "e1 ≤ e2" := (BinOp LeOp e1%E e2%E)
  (at level 70) : expr_scope.
Notation "e1 < e2" := (e1+#1 ≤ e2)%E
  (at level 70) : expr_scope.
Notation "e1 = e2" := (BinOp EqOp e1%E e2%E)
  (at level 70) : expr_scope.
(* The unicode ← is already part of the notation "_ ← _; _" for bind. *)
Notation "e1 <-ˢᶜ e2" := (Write ScOrd e1%E e2%E)
  (at level 80) : expr_scope.
Notation "e1 <- e2" := (Write Na1Ord e1%E e2%E)
  (at level 80) : expr_scope.
Notation "'rec:' f xl := e" := (Rec f%binder xl%binder e%E)
  (at level 102, f, xl at level 1, e at level 200) : expr_scope.
Notation "'rec:' f xl := e" := (locked (RecV f%binder xl%binder e%E))
  (at level 102, f, xl at level 1, e at level 200) : val_scope.
Notation "e1 +ₗ e2" := (BinOp OffsetOp e1%E e2%E)
  (at level 50, left associativity) : expr_scope.

(** Derived notions. The notations for let and seq are stated
explicitly instead of relying on the Notations Let and Seq as defined
above. This is needed because App is now a coercion, and these
notations are otherwise not pretty printed back accordingly. *)

Notation "λ: xl , e" := (Lam xl%binder e%E)
  (at level 102, xl at level 1, e at level 200) : expr_scope.
Notation "λ: xl , e" := (locked (LamV xl%binder e%E))
  (at level 102, xl at level 1, e at level 200) : val_scope.

Notation "'fnrec:' f xl := e" := (rec: f (BNamed "return"::xl) := e)%E
  (at level 102, f, xl at level 1, e at level 200) : expr_scope.
Notation "'fnrec:' f xl := e" := (rec: f (BNamed "return"::xl) := e)%V
  (at level 102, f, xl at level 1, e at level 200) : val_scope.
Notation "'fn:' xl := e" := (fnrec: <> xl := e)%E
  (at level 102, xl at level 1, e at level 200) : expr_scope.
Notation "'fn:' xl := e" := (fnrec: <> xl := e)%V
  (at level 102, xl at level 1, e at level 200) : val_scope.
Notation "'return:'" := "return" : expr_scope.

Notation "'let:' x := e1 'in' e2" :=
  ((Lam (@cons binder x%binder nil) e2%E) (@cons expr e1%E nil))
  (at level 102, x at level 1, e1, e2 at level 150) : expr_scope.
Notation "e1 ;; e2" := (let: <> := e1 in e2)%E
  (at level 100, e2 at level 200, format "e1  ;;  e2") : expr_scope.
(* These are not actually values, but we want them to be pretty-printed. *)
Notation "'let:' x := e1 'in' e2" :=
  (LamV (@cons binder x%binder nil) e2%E (@cons expr e1%E nil))
  (at level 102, x at level 1, e1, e2 at level 150) : val_scope.
Notation "e1 ;; e2" := (let: <> := e1 in e2)%V
  (at level 100, e2 at level 200, format "e1  ;;  e2") : val_scope.

Notation "'letcont:' k xl := e1 'in' e2" :=
  ((Lam (@cons binder k%binder nil) e2%E) [Rec k%binder xl%binder e1%E])
  (at level 102, k, xl at level 1, e1, e2 at level 150) : expr_scope.
Notation "'withcont:' k1 ':' e1 'cont:' k2 xl := e2" :=
  ((Lam (@cons binder k1%binder nil) e1%E) [Rec k2%binder ((fun _ : eq k1%binder k2%binder => xl%binder) eq_refl) e2%E])
  (only parsing, at level 151, k1, k2, xl at level 1, e2 at level 150) : expr_scope.

Notation "'call:' f args → k" := (f (@cons expr (λ: ["_r"], k ["_r"]) args))%E
  (only parsing, at level 102, f, args, k at level 1) : expr_scope.
Notation "'letcall:' x := f args 'in' e" :=
  (letcont: "_k" [ x ] := e in call: f args → "_k")%E
  (at level 102, x, f, args at level 1, e at level 150) : expr_scope.

(* These notations unfortunately do not print.  Also, I don't think
   we would even want them to print in general.
   TODO: Introduce a Definition. *)
Notation "e1 '<-{Σ' i } '()'" := (e1 <- #i)%E
  (only parsing, at level 80) : expr_scope.
Notation "e1 '<-{Σ' i } e2" := (e1 <-{Σ i} () ;; e1+ₗ#1 <- e2)%E
  (at level 80, format "e1 <-{Σ  i }  e2") : expr_scope.
```

---

## Appendix B: example programs (non-normative)

The λRust library code in the development, quoted verbatim. bapak uses these
as its M0 round-trip corpus and M1 run corpus
(`bapak/tests/lambda_rust/`).

### B.1 `swap`

`lib/swap.v:5-11@4b96b6d`

```coq
Definition swap : val :=
  rec: "swap" ["p1";"p2";"len"] :=
    if: "len" ≤ #0 then #☠
    else let: "x" := !"p1" in
         "p1" <- !"p2";;
         "p2" <- "x";;
         "swap" ["p1" +ₗ #1 ; "p2" +ₗ #1 ; "len" - #1].
```

### B.2 `memcpy`

`lib/memcpy.v:5-9@4b96b6d`

```coq
Definition memcpy : val :=
  rec: "memcpy" ["dst";"len";"src"] :=
    if: "len" ≤ #0 then #☠
    else "dst" <- !"src";;
         "memcpy" ["dst" +ₗ #1 ; "len" - #1 ; "src" +ₗ #1].
```

### B.3 `new` and `delete`

`lib/new_delete.v:5-13@4b96b6d`

```coq
Definition new : val :=
  λ: ["n"],
    if: "n" ≤ #0 then #((42%positive, 1337):loc)
    else Alloc "n".

Definition delete : val :=
  λ: ["n"; "loc"],
    if: "n" ≤ #0 then #☠
    else Free "n" "loc".
```

`new` returns the dangling location `(42, 1337)` for size 0, since `Alloc 0`
is stuck (§6.6).

### B.4 Spin lock

`lib/lock.v:7-12@4b96b6d`

```coq
Definition mklock_unlocked : val := λ: ["l"], "l" <- #false.
Definition mklock_locked : val := λ: ["l"], "l" <- #true.
Definition try_acquire : val := λ: ["l"], CAS "l" #false #true.
Definition acquire : val :=
  rec: "acquire" ["l"] := if: try_acquire ["l"] then #☠ else "acquire" ["l"].
Definition release : val := λ: ["l"], "l" <-ˢᶜ #false.
```

### B.5 `spawn` / `finish` / `join`

`lib/spawn.v:9-28@4b96b6d`

```coq
Definition spawn : val :=
  λ: ["f"],
    let: "c" := Alloc #2 in
    "c" <- #0;; (* Initialize "sent" field to 0 (non-atomically). *)
    Fork ("f" ["c"]);;
    "c".
Definition finish : val :=
  λ: ["c"; "v"],
    "c" +ₗ #1 <- "v";; (* Store data (non-atomically). *)
    "c" <-ˢᶜ #1;; (* Signal that we finished (atomically!) *)
    #☠.
Definition join : val :=
  rec: "join" ["c"] :=
    if: !ˢᶜ"c" then
      (* The thread finished, we can non-atomically load the data. *)
      let: "v" := !("c" +ₗ #1) in
      Free #2 "c";;
      "v"
    else
      "join" ["c"].
```

### B.6 `Arc` reference counting

`lib/arc.v:31-99@4b96b6d`

```coq
Definition strong_count : val :=
  λ: ["l"], !ˢᶜ"l".

Definition weak_count : val :=
  λ: ["l"], !ˢᶜ("l" +ₗ #1).

Definition clone_arc : val :=
  rec: "clone" ["l"] :=
    let: "strong" := !ˢᶜ"l" in
    if: CAS "l" "strong" ("strong" + #1) then #☠ else "clone" ["l"].

Definition clone_weak : val :=
  rec: "clone" ["l"] :=
    let: "weak" := !ˢᶜ("l" +ₗ #1) in
    if: CAS ("l" +ₗ #1) "weak" ("weak" + #1) then #☠ else "clone" ["l"].

Definition downgrade : val :=
  rec: "downgrade" ["l"] :=
    let: "weak" := !ˢᶜ("l" +ₗ #1) in
    if: "weak" = #(-1) then
      (* -1 in weak indicates that somebody locked the counts; let's spin. *)
      "downgrade" ["l"]
    else
      if: CAS ("l" +ₗ #1) "weak" ("weak" + #1) then #☠
      else "downgrade" ["l"].

Definition upgrade : val :=
  rec: "upgrade" ["l"] :=
    let: "strong" := !ˢᶜ"l" in
    if: "strong" = #0 then #false
    else
      if: CAS "l" "strong" ("strong" + #1) then #true
      else "upgrade" ["l"].

Definition drop_weak : val :=
  rec: "drop" ["l"] :=
    (* This can ignore the lock because the lock is only held when there
       are no other weak refs in existence, so this code will never be called
       with the lock held. *)
    let: "weak" := !ˢᶜ("l" +ₗ #1) in
    if: CAS ("l" +ₗ #1) "weak" ("weak" - #1) then "weak" = #1
    else "drop" ["l"].

Definition drop_arc : val :=
  rec: "drop" ["l"] :=
    let: "strong" := !ˢᶜ"l" in
    if: CAS "l" "strong" ("strong" - #1) then "strong" = #1
    else "drop" ["l"].

Definition try_unwrap : val :=
  λ: ["l"], CAS "l" #1 #0.

Definition is_unique : val :=
  λ: ["l"],
    (* Try to acquire the lock for the last ref by CASing weak count from 1 to -1. *)
    if: CAS ("l" +ₗ #1) #1 #(-1) then
      let: "strong" := !ˢᶜ"l" in
      let: "unique" := "strong" = #1 in
      "l" +ₗ #1 <-ˢᶜ #1;;
      "unique"
    else
      #false.

Definition try_unwrap_full : val :=
  λ: ["l"],
    if: CAS "l" #1 #0 then
      if: !ˢᶜ("l" +ₗ #1) = #1 then "l" <- #1;; #0
      else #1
    else #2.
```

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

No disagreement was found. This spec follows `4b96b6d` throughout.
