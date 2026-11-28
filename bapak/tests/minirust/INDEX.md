# MiniRust test triage

Every test in MiniRust at commit `d55ab41`, with what bapak does with it.
Generated once; edit by hand from here on. A test is **ported** (a bapak test
exists here), **skip** (no λRust counterpart) or **deferred** (depends on a
feature bapak has not decided on yet).

**State of the ported tests (M1).** Every `pass/`, `trap/` and `ub/` test is
written in core λRust (`layer: core`, ADR-20) and runs in `cargo test`
(`tests/minirust.rs`). The two `typeerr/` tests stay placeholders until the
M2 type checker exists; their core twins in `ub/` run.

Where MiniRust and the λRust spec (`docs/lambda-rust-spec.md`) disagree, the
test follows the spec and says so in a `SPEC DIFFERS FROM MINIRUST` note.
Such tests are marked † below. Tests that use a prelude helper in place of a
missing λRust operation (`*`, old-value CAS) are marked ‡ (ADR-18).

## `tooling/minimize/tests` (Rust programs)

| Upstream | Status | bapak test / reason |
|---|---|---|
| `panic/array_out_of_bounds.rs` | ported | [`trap/array_out_of_bounds`](trap/array_out_of_bounds.bpk) |
| `panic/assert.rs` | deferred | division/remainder; deferred until bapak decides whether to add `/` (λRust has none) |
| `panic/catch_unwind_abort.rs` | skip | unwinding/`catch_unwind`; λRust has no unwinding |
| `panic/slice_out_of_bounds.rs` | skip | slices, `str` and wide pointers; not in λRust |
| `panic/struct_abort.rs` | skip | unwinding/`catch_unwind`; λRust has no unwinding |
| `panic/struct_unwind.rs` | skip | unwinding/`catch_unwind`; λRust has no unwinding |
| `pass/align.rs` | skip | alignment; λRust memory is cells with no alignment |
| `pass/align_of_val.rs` | skip | alignment; λRust memory is cells with no alignment |
| `pass/array.rs` | ported | [`pass/array`](pass/array.bpk) |
| `pass/atomic.rs` | ported | [`pass/atomic`](pass/atomic.bpk) ‡ |
| `pass/bool.rs` | ported | [`pass/bool`](pass/bool.bpk) |
| `pass/calls.rs` | ported | [`pass/calls`](pass/calls.bpk) ‡ |
| `pass/casts.rs` | skip | integer width casts; bapak has a single integer type |
| `pass/catch_unwind.rs` | skip | unwinding/`catch_unwind`; λRust has no unwinding |
| `pass/closure.rs` | skip | closures/iterators; not in λRust (ADR-3) |
| `pass/closure_iterator_combinator.rs` | skip | closures/iterators; not in λRust (ADR-3) |
| `pass/const.rs` | skip | consts/statics/globals; λRust has no global memory |
| `pass/const_gap.rs` | skip | consts/statics/globals; λRust has no global memory |
| `pass/drop.rs` | skip | drop glue; λRust frees explicitly with `delete` |
| `pass/enum_direct_tag.rs` | skip | layout/`repr`/niche details; λRust sums have one tag cell |
| `pass/enum_niche_tag.rs` | skip | layout/`repr`/niche details; λRust sums have one tag cell |
| `pass/enums.rs` | ported | [`pass/enums`](pass/enums.bpk) |
| `pass/exit.rs` | ported | [`pass/exit`](pass/exit.bpk) |
| `pass/fn_def.rs` | skip | closures/iterators; not in λRust (ADR-3) |
| `pass/fn_ptr.rs` | ported | [`pass/fn_ptr`](pass/fn_ptr.bpk) |
| `pass/generic_promoted.rs` | skip | consts/statics/globals; λRust has no global memory |
| `pass/generics.rs` | ported | [`pass/generics`](pass/generics.bpk) |
| `pass/i64.rs` | ported | [`pass/i64`](pass/i64.bpk) ‡ |
| `pass/if.rs` | ported | [`pass/if`](pass/if.bpk) |
| `pass/intrinsic_alloc_dealloc.rs` | ported | [`pass/alloc_dealloc`](pass/alloc_dealloc.bpk) |
| `pass/iter.rs` | skip | closures/iterators; not in λRust (ADR-3) |
| `pass/let_underscore_place_mention.rs` | skip | rustc/MIR translation detail (minimizer regression test) |
| `pass/locks.rs` | ported | [`pass/locks`](pass/locks.bpk) |
| `pass/match.rs` | ported | [`pass/match`](pass/match.bpk) |
| `pass/mut_static.rs` | skip | consts/statics/globals; λRust has no global memory |
| `pass/never.rs` | skip | rustc/MIR translation detail (minimizer regression test) |
| `pass/no_provenance_zero_sized.rs` | skip | zero-sized-type corner cases specific to Rust's layout |
| `pass/nullary_op.rs` | skip | alignment; λRust memory is cells with no alignment |
| `pass/ops.rs` | ported | [`pass/ops`](pass/ops.bpk) ‡ (partial) |
| `pass/overflow.rs` | ported | [`trap/overflow_add`](trap/overflow_add.bpk), [`trap/overflow_sub`](trap/overflow_sub.bpk) |
| `pass/packed.rs` | skip | alignment; λRust memory is cells with no alignment |
| `pass/ptr.rs` | skip | pointer provenance and int↔ptr casts; λRust locations are abstract |
| `pass/ref.rs` | ported | [`pass/ref`](pass/ref.bpk) |
| `pass/ref_mut.rs` | ported | [`pass/ref_mut`](pass/ref_mut.bpk) |
| `pass/relocation.rs` | skip | pointer provenance and int↔ptr casts; λRust locations are abstract |
| `pass/relocation2.rs` | skip | pointer provenance and int↔ptr casts; λRust locations are abstract |
| `pass/repeat.rs` | skip | consts/statics/globals; λRust has no global memory |
| `pass/scalar_tuple.rs` | skip | consts/statics/globals; λRust has no global memory |
| `pass/size_of_val.rs` | skip | slices, `str` and wide pointers; not in λRust |
| `pass/slice.rs` | skip | slices, `str` and wide pointers; not in λRust |
| `pass/small_arrays.rs` | skip | consts/statics/globals; λRust has no global memory |
| `pass/spawn.rs` | ported | [`pass/spawn`](pass/spawn.bpk) |
| `pass/static.rs` | skip | consts/statics/globals; λRust has no global memory |
| `pass/stderr.rs` | skip | MiniRust print intrinsic checks; bapak print is a std library |
| `pass/stdlib_mir.rs` | skip | rustc/MIR translation detail (minimizer regression test) |
| `pass/stdout.rs` | ported | [`pass/stdout`](pass/stdout.bpk) |
| `pass/str.rs` | skip | slices, `str` and wide pointers; not in λRust |
| `pass/struct.rs` | ported | [`pass/struct`](pass/struct.bpk) |
| `pass/trait.rs` | skip | traits, trait objects or vtables; not in λRust |
| `pass/trait_object.rs` | skip | traits, trait objects or vtables; not in λRust |
| `pass/trivial_generic.rs` | ported | [`pass/trivial_generic`](pass/trivial_generic.bpk) |
| `pass/tuples.rs` | ported | [`pass/tuples`](pass/tuples.bpk) |
| `pass/union.rs` | skip | unions; not in λRust |
| `pass/zero_size_access.rs` | skip | zero-sized-type corner cases specific to Rust's layout |
| `pass/zst.rs` | skip | zero-sized-type corner cases specific to Rust's layout |
| `ub/assume.rs` | skip | validity-on-creation UB (enum tags, bools, refs, assume); λRust has none |
| `ub/catch_unwind.rs` | skip | unwinding/`catch_unwind`; λRust has no unwinding |
| `ub/dangling_vtable.rs` | skip | traits, trait objects or vtables; not in λRust |
| `ub/deref_dangling_ref.rs` | ported | [`ub/dangling_ref_read`](ub/dangling_ref_read.bpk) †: a dangling reference is not UB in λRust, so the port reads through it; [`typeerr/free_while_borrowed`](typeerr/free_while_borrowed.bpk) (placeholder until M2) |
| `ub/deref_null_ref.rs` | skip | pointer provenance and int↔ptr casts; λRust locations are abstract |
| `ub/deref_unaligned_ref.rs` | skip | alignment; λRust memory is cells with no alignment |
| `ub/destroy_prov.rs` | skip | pointer provenance and int↔ptr casts; λRust locations are abstract |
| `ub/div_by_zero.rs` | deferred | division/remainder; deferred until bapak decides whether to add `/` (λRust has none) |
| `ub/enum_mark_used_bytes.rs` | skip | layout/`repr`/niche details; λRust sums have one tag cell |
| `ub/enum_niche_discriminant.rs` | skip | layout/`repr`/niche details; λRust sums have one tag cell |
| `ub/enum_ub_discriminant.rs` | skip | validity-on-creation UB (enum tags, bools, refs, assume); λRust has none |
| `ub/inv_bool.rs` | skip | validity-on-creation UB (enum tags, bools, refs, assume); λRust has none |
| `ub/let_underscore_place_mention.rs` | skip | rustc/MIR translation detail (minimizer regression test) |
| `ub/null_fn_ptr.rs` | skip | pointer provenance and int↔ptr casts; λRust locations are abstract |
| `ub/nullptr.rs` | skip | pointer provenance and int↔ptr casts; λRust locations are abstract |
| `ub/ptr_add_overflow.rs` | skip | pointer provenance and int↔ptr casts; λRust locations are abstract |
| `ub/ptr_byte_order_matters.rs` | skip | pointer provenance and int↔ptr casts; λRust locations are abstract |
| `ub/ptr_offset_from_unsigned.rs` | skip | pointer provenance and int↔ptr casts; λRust locations are abstract |
| `ub/ptr_offset_not_multiple.rs` | skip | pointer provenance and int↔ptr casts; λRust locations are abstract |
| `ub/return_ref_to_local.rs` | ported | [`ub/use_after_free`](ub/use_after_free.bpk), [`typeerr/return_ref_to_local`](typeerr/return_ref_to_local.bpk) (placeholder until M2) |
| `ub/slice_dangling.rs` | skip | slices, `str` and wide pointers; not in λRust |
| `ub/unaligned.rs` | skip | alignment; λRust memory is cells with no alignment |
| `ub/unaligned_zst.rs` | skip | zero-sized-type corner cases specific to Rust's layout |
| `ub/wrong_vtable.rs` | skip | traits, trait objects or vtables; not in λRust |
| `pass/tree_borrows/*`, `ub/tree_borrows/**` (48 files) | skip | Tree Borrows aliasing model; λRust has no operational aliasing UB (ADR open question 4) |

## `tooling/minitest/src/tests` (MiniRust builder-API tests)

Listed per file. Where a file is ported, only the named `#[test]` functions
were taken; the rest of that file is skipped for the reasons in the
porting notes.

| Upstream | Status | bapak test / reason |
|---|---|---|
| `abort.rs` | ported | [`trap/abort`](trap/abort.bpk) (abort) |
| `align.rs` | skip | alignment; λRust memory is cells with no alignment |
| `assume.rs` | skip | validity-on-creation UB (enum tags, bools, refs, assume); λRust has none |
| `atomic.rs` | skip | covered by a ported test listed above |
| `atomic_fetch.rs` | skip | covered by a ported test listed above |
| `blocks.rs` | skip | MiniRust well-formedness of its own IR; bapak's equivalents are parser/checker tests |
| `bool.rs` | skip | covered by a ported test listed above |
| `builder_api.rs` | skip | MiniRust's Rust builder API |
| `call.rs` | skip | call-ABI mismatch checks; bapak's checker rules these out statically |
| `calling_convention.rs` | skip | call-ABI mismatch checks; bapak's checker rules these out statically |
| `catch_unwind.rs` | skip | unwinding/`catch_unwind`; λRust has no unwinding |
| `compare_exchange.rs` | ported | [`pass/compare_exchange`](pass/compare_exchange.bpk) (compare_exchange_success) †: λRust `CAS` returns a bool, so the expected stdout is `1 1 1 0`, not `1 0 1 1` |
| `compute_align.rs` | skip | alignment; λRust memory is cells with no alignment |
| `compute_size.rs` | skip | layout/`repr`/niche details; λRust sums have one tag cell |
| `concurrency.rs` | ported | [`pass/arbitrary_order`](pass/arbitrary_order.bpk) (arbitrary_order) |
| `data_race.rs` | ported | [`pass/race_free_accesses`](pass/race_free_accesses.bpk) (atomic_load_atomic_load, atomic_load_atomic_store, atomic_store_atomic_store, atomic_load_non_atomic_load, non_atomic_load_non_atomic_load), one file per racing pair: [`ub/data_race_atomic_load_non_atomic_store`](ub/data_race_atomic_load_non_atomic_store.bpk), [`ub/data_race_atomic_store_non_atomic_load`](ub/data_race_atomic_store_non_atomic_load.bpk), [`ub/data_race_atomic_store_non_atomic_store`](ub/data_race_atomic_store_non_atomic_store.bpk), [`ub/data_race_non_atomic_load_non_atomic_store`](ub/data_race_non_atomic_load_non_atomic_store.bpk), [`ub/data_race_non_atomic_store_non_atomic_store`](ub/data_race_non_atomic_store_non_atomic_store.bpk). All ten pairs checked against `nonracing_accesses`; spec and MiniRust agree |
| `dereferenceable.rs` | skip | validity-on-creation UB (enum tags, bools, refs, assume); λRust has none |
| `enum_discriminant.rs` | skip | layout/`repr`/niche details; λRust sums have one tag cell |
| `enum_downcast.rs` | skip | layout/`repr`/niche details; λRust sums have one tag cell |
| `enum_representation.rs` | skip | layout/`repr`/niche details; λRust sums have one tag cell |
| `expose.rs` | skip | pointer provenance and int↔ptr casts; λRust locations are abstract |
| `heap_intrinsics.rs` | ported | [`pass/dynamic_memory`](pass/dynamic_memory.bpk) (dynamic_memory, dealloc_success), [`ub/free_wrong_size`](ub/free_wrong_size.bpk) (mem_dealloc_wrong_size), [`ub/free_not_block_start`](ub/free_not_block_start.bpk) (mem_dealloc_not_beginning), [`ub/free_non_pointer`](ub/free_non_pointer.bpk) (mem_dealloc_inv_ptr) |
| `ill_formed.rs` | skip | MiniRust well-formedness of its own IR; bapak's equivalents are parser/checker tests |
| `int.rs` | deferred | division/remainder; deferred until bapak decides whether to add `/` (λRust has none) |
| `locals.rs` | skip | covered by a ported test listed above |
| `locks.rs` | skip | MiniRust lock intrinsics' argument checking; bapak locks are a std library |
| `main.rs` | skip | MiniRust's Rust builder API |
| `mod.rs` | skip | MiniRust's Rust builder API |
| `negative_index.rs` | ported | [`ub/negative_index`](ub/negative_index.bpk) (negative_index): `[(); 2]` becomes two int cells, since `Alloc #0` is stuck |
| `no_preserve_padding.rs` | skip | layout/`repr`/niche details; λRust sums have one tag cell |
| `no_preserve_prov.rs` | skip | pointer provenance and int↔ptr casts; λRust locations are abstract |
| `null.rs` | skip | pointer provenance and int↔ptr casts; λRust locations are abstract |
| `packed.rs` | skip | alignment; λRust memory is cells with no alignment |
| `place_mention.rs` | skip | rustc/MIR translation detail (minimizer regression test) |
| `print.rs` | skip | MiniRust print intrinsic checks; bapak print is a std library |
| `ptr.rs` | skip | pointer provenance and int↔ptr casts; λRust locations are abstract |
| `ptr_offset.rs` | ported | [`ub/out_of_bounds`](ub/out_of_bounds.bpk) (ptr_offset_out_of_bounds, ptr_offset_inbounds) †: `+ₗ` never fails in λRust, so the port accesses the pointer |
| `ptr_offset_from.rs` | skip | pointer provenance and int↔ptr casts; λRust locations are abstract |
| `raw_eq.rs` | skip | layout/`repr`/niche details; λRust sums have one tag cell |
| `return_.rs` | skip | MiniRust well-formedness of its own IR; bapak's equivalents are parser/checker tests |
| `slice.rs` | skip | slices, `str` and wide pointers; not in λRust |
| `spawn_join.rs` | skip | covered by a ported test listed above |
| `switch.rs` | skip | covered by a ported test listed above |
| `too_large_alloc.rs` | skip | layout/`repr`/niche details; λRust sums have one tag cell |
| `trait_object.rs` | skip | traits, trait objects or vtables; not in λRust |
| `uninit_read.rs` | ported | [`ub/poison_use`](ub/poison_use.bpk) (uninit_read) |
| `unreachable.rs` | skip | MiniRust well-formedness of its own IR; bapak's equivalents are parser/checker tests |
| `unsized_struct.rs` | skip | slices, `str` and wide pointers; not in λRust |
| `unwind_payload.rs` | skip | unwinding/`catch_unwind`; λRust has no unwinding |
| `unwinding.rs` | skip | unwinding/`catch_unwind`; λRust has no unwinding |
| `wide_ptr.rs` | skip | slices, `str` and wide pointers; not in λRust |
| `zst.rs` | skip | zero-sized-type corner cases specific to Rust's layout |
