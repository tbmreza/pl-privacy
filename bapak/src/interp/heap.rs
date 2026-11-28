//! The heap. Spec §3 (lang.v:87-90@4b96b6d) and §5.3 (lang.v:182-192).

use std::collections::BTreeMap;

use crate::core::syntax::{Block, E, Expr, Loc};

/// Spec: `lock_state` (lang.v:88-89@4b96b6d).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LockState {
    /// `WSt`: a non-atomic write is in progress.
    W,
    /// `RSt n`: `n` non-atomic reads are in progress.
    R(u32),
}

/// Bookkeeping about a block that the spec's state does not keep. It is
/// used **only** to explain why a thread is stuck (use-after-free vs.
/// out-of-bounds). It never decides whether a step happens.
#[derive(Clone, Copy, Debug)]
pub struct BlockInfo {
    pub size: i64,
    pub freed: bool,
}

/// Spec: `state := gmap loc (lock_state * val)` (lang.v:90@4b96b6d).
#[derive(Debug, Default)]
pub struct Heap {
    cells: BTreeMap<Loc, (LockState, E)>,
    /// Diagnostics only; see [`BlockInfo`].
    pub blocks: BTreeMap<Block, BlockInfo>,
    next_block: Block,
}

/// Why a location is not allocated (diagnostics only).
pub enum Missing {
    /// The block was allocated and has been freed.
    Freed,
    /// The block is live but the offset is outside it.
    OutOfBounds { size: i64 },
    /// No block with this number was ever allocated.
    NeverAllocated,
}

impl Heap {
    /// `σ !! l`.
    pub fn get(&self, l: Loc) -> Option<&(LockState, E)> {
        self.cells.get(&l)
    }

    /// `<[l := x]> σ`, for an `l` already in the map.
    pub fn set(&mut self, l: Loc, st: LockState, v: E) {
        debug_assert!(v.is_val());
        self.cells.insert(l, (st, v));
    }

    pub fn set_lock(&mut self, l: Loc, st: LockState) {
        if let Some(c) = self.cells.get_mut(&l) {
            c.0 = st;
        }
    }

    /// Picks the location for `AllocS` (lang.v:318-324@4b96b6d): any `l`
    /// with `∀ m, σ !! (l +ₗ m) = None`. bapak picks offset 0 of a block
    /// number that has never been used, which satisfies the side condition
    /// (cf. `fresh_block`/`alloc_fresh`, lang.v:434-456@4b96b6d). Block
    /// numbers are not reused, so a stale pointer never aliases a new block.
    pub fn fresh_block(&mut self) -> Loc {
        // Cells only come from `init_mem`, which records the block, so an
        // unrecorded block number has no cells.
        self.next_block = self.next_block.max(1);
        while self.blocks.contains_key(&self.next_block) {
            self.next_block += 1;
        }
        let b = self.next_block;
        self.next_block += 1;
        Loc {
            block: b,
            offset: 0,
        }
    }

    /// Spec: `init_mem l n σ` (lang.v:182-186@4b96b6d): `n` cells of
    /// `(RSt 0, ☠)`.
    pub fn init_mem(&mut self, l: Loc, n: i64) {
        for i in 0..n {
            self.cells.insert(
                Loc {
                    block: l.block,
                    offset: l.offset + i,
                },
                (LockState::R(0), Expr::poison()),
            );
        }
        self.blocks.insert(
            l.block,
            BlockInfo {
                size: n,
                freed: false,
            },
        );
    }

    /// Spec: `free_mem l n σ` (lang.v:188-192@4b96b6d).
    pub fn free_mem(&mut self, l: Loc, n: i64) {
        for i in 0..n {
            self.cells.remove(&Loc {
                block: l.block,
                offset: l.offset + i,
            });
        }
        if let Some(b) = self.blocks.get_mut(&l.block) {
            b.freed = true;
        }
    }

    /// The side condition of `FreeS` (lang.v:325-331@4b96b6d):
    /// `∀ m, is_Some (σ !! (l +ₗ m)) ↔ 0 ≤ m < n`.
    pub fn is_exact_block(&self, l: Loc, n: i64) -> bool {
        let lo = Loc {
            block: l.block,
            offset: i64::MIN,
        };
        let hi = Loc {
            block: l.block,
            offset: i64::MAX,
        };
        let mut count: i64 = 0;
        for (cell, _) in self.cells.range(lo..=hi) {
            let m = cell.offset as i128 - l.offset as i128;
            if !(0..n as i128).contains(&m) {
                return false;
            }
            count += 1;
        }
        count == n
    }

    /// Classifies a location with `σ !! l = None`, for diagnostics.
    pub fn missing(&self, l: Loc) -> Missing {
        match self.blocks.get(&l.block) {
            Some(b) if b.freed => Missing::Freed,
            Some(b) => Missing::OutOfBounds { size: b.size },
            None => Missing::NeverAllocated,
        }
    }
}
