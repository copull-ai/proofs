// SPDX-License-Identifier: MIT
// Copyright (c) 2026 Natsuki Yamaguchi ("Copull")
// https://copull.ai | https://github.com/copull-ai/proofs
#![no_std]
#![forbid(unsafe_code)]

//! Checked transitions, finite closure and dense indexing for dependency cones.
//! This is an independent Rust implementation of the arithmetic specified
//! in ExportConeSlicerCore.lean. The compiler-generated definition is in C.
//! Slices and working storage are supplied by the caller.

/// Biased high digit pair for an empty prefix. Zero denotes rejection.
pub const START: u64 = 4_294_967_296;
/// Strict upper bound on the number of selected expressions.
pub const LIMIT: u64 = 1_073_741_824;
const BASE: u64 = 65_536;

/// Errors are explicit even for a missing index with a plausible prefix count.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Fault {
    Rejected,
    Bounds,
    Capacity,
    Missing,
    Order,
    Rank,
}

/// The largest argument pair here is (2^32 - 1, 2^30 - 1).
const fn encode(cursor: u64, used: u64) -> u64 {
    BASE * (BASE * (used + 1)) + cursor
}

/// One transition on seven arbitrary words, including malformed ones.
/// Kinds 0 and 1 visit ordinary and expression rows. Kind 2 checks an
/// incoming prerequisite before its source. Kind 3 checks the final counts.
/// For rows, target is the proposed ordinal. For end it is the expected
/// number of expressions. An invalid input returns the absorbing word 0.
#[must_use]
#[inline(never)]
pub const fn export_cone_step_kernel(
    word: u64,
    mark: u64,
    kind: u64,
    target: u64,
    cursor: u64,
    total: u64,
    used: u64,
) -> u64 {
    if total >= START || cursor > total || used >= LIMIT || used > cursor {
        return 0;
    }
    if word != encode(cursor, used) || mark > 1 {
        return 0;
    }
    let advance = match kind {
        0 | 1 if target == cursor => mark,
        2 if mark == 1 && target < cursor && cursor < total => 0,
        3 if mark == 1 && target == used && cursor == total => 0,
        _ => return 0,
    };
    let next = cursor + advance;
    let expressions = used + kind * advance;
    if next > total || expressions >= LIMIT {
        0
    } else {
        encode(next, expressions)
    }
}

/// A fixed total is part of the context. The caller supplies independent
/// prefix counts at every event. The rejected state cannot be reset in place.
pub struct Replay {
    word: u64,
    total: u64,
}

impl Replay {
    pub fn new(total: u64) -> Result<Self, Fault> {
        if total >= START {
            return Err(Fault::Bounds);
        }
        Ok(Self { word: START, total })
    }

    pub const fn word(&self) -> u64 {
        self.word
    }

    /// Retain the rejected state even if the caller ignores the error.
    pub fn accept(
        &mut self,
        mark: u64,
        kind: u64,
        destination: u64,
        cursor: u64,
        expressions: u64,
    ) -> Result<(), Fault> {
        self.word = export_cone_step_kernel(
            self.word,
            mark,
            kind,
            destination,
            cursor,
            self.total,
            expressions,
        );
        if self.word == 0 {
            Err(Fault::Rejected)
        } else {
            Ok(())
        }
    }

    /// The end check consumes the replay, preventing accidental reuse.
    pub fn finish(mut self, count: u64, cursor: u64, used: u64) -> Result<u64, Fault> {
        self.accept(1, 3, count, cursor, used)?;
        Ok(self.word)
    }
}

/// Check an ID against a table prefix. For names and levels the initial
/// prefix includes the implicit zero entry. No cross-sort ID comparison.
pub fn earlier(mark: bool, target: u32, seen: u32) -> Result<(), Fault> {
    let n = u64::from(seen);
    let word = START + n;
    let test = export_cone_step_kernel(word, u64::from(mark), 2, u64::from(target), n, n + 1, 0);
    if test == word {
        Ok(())
    } else if mark {
        Err(Fault::Order)
    } else {
        Err(Fault::Missing)
    }
}

/// Union a set of requesting lanes into a node's membership word.
pub fn inherit(masks: &mut [u64], id: u32, lanes: u64) -> Result<bool, Fault> {
    let slot = masks.get_mut(id as usize).ok_or(Fault::Bounds)?;
    let changed = lanes & !*slot != 0;
    *slot |= lanes;
    Ok(changed)
}

/// For a topologically numbered graph, take the least downward closure
/// in each of 64 lanes. Arbitrary edge order is allowed. Check the full
/// domain before modifying the caller's slice.
pub fn close_dag(masks: &mut [u64], edges: &[(u32, u32)]) -> Result<(), Fault> {
    for &(source, target) in edges {
        if source as usize >= masks.len() {
            return Err(Fault::Bounds);
        }
        if target >= source {
            return Err(Fault::Order);
        }
    }
    loop {
        let mut changed = false;
        for &(source, target) in edges {
            let lanes = *masks.get(source as usize).ok_or(Fault::Bounds)?;
            changed |= inherit(masks, target, lanes)?;
        }
        if !changed {
            return Ok(());
        }
    }
}

/// Check all 64 selections without modifying them.
pub fn validate_dag(masks: &[u64], edges: &[(u32, u32)]) -> Result<(), Fault> {
    for &(source, target) in edges {
        let lanes = *masks.get(source as usize).ok_or(Fault::Bounds)?;
        if target >= source {
            return Err(Fault::Order);
        }
        let retained = *masks.get(target as usize).ok_or(Fault::Bounds)?;
        if lanes & !retained != 0 {
            return Err(Fault::Missing);
        }
    }
    Ok(())
}

/// Count the survivors strictly before a slot, without implying membership.
pub fn rank1(bits: &[u64], id: u32) -> Result<u32, Fault> {
    let full = (id >> 6) as usize;
    let head = bits.get(..full).ok_or(Fault::Bounds)?;
    let mut count = 0u32;
    for x in head {
        count = count.checked_add(x.count_ones()).ok_or(Fault::Capacity)?;
    }
    let rem = id & 63;
    if rem != 0 {
        let x = *bits.get(full).ok_or(Fault::Bounds)?;
        count = count
            .checked_add((x & ((1u64 << rem) - 1)).count_ones())
            .ok_or(Fault::Capacity)?;
    }
    Ok(count)
}

/// Populate one prefix count per bitmap word. Reject set padding bits.
pub fn build_index(bits: &[u64], bases: &mut [u32], size: u32) -> Result<u32, Fault> {
    if bits.len() != size.div_ceil(64) as usize || bases.len() != bits.len() {
        return Err(Fault::Bounds);
    }
    let rem = size & 63;
    if rem != 0 && (*bits.last().ok_or(Fault::Bounds)? >> rem) != 0 {
        return Err(Fault::Bounds);
    }
    let mut count = 0u32;
    for (&word, base) in bits.iter().zip(bases.iter_mut()) {
        *base = count;
        count = count
            .checked_add(word.count_ones())
            .ok_or(Fault::Capacity)?;
    }
    Ok(count)
}

/// Return both the prefix and the membership bit. The bases must come
/// from build_index on the same bitmap, with no intervening changes.
pub fn lookup(bits: &[u64], bases: &[u32], size: u32, id: u32) -> Result<(u32, bool), Fault> {
    if id >= size {
        return Err(Fault::Bounds);
    }
    let w = (id >> 6) as usize;
    let bit = 1u64 << (id & 63);
    let x = *bits.get(w).ok_or(Fault::Bounds)?;
    let base = *bases.get(w).ok_or(Fault::Bounds)?;
    let rank = base
        .checked_add((x & (bit - 1)).count_ones())
        .ok_or(Fault::Capacity)?;
    Ok((rank, x & bit != 0))
}

/// Only a survivor has an address. In the two one-based tables the
/// sentinel occupies bit zero and supplies the origin automatically.
pub fn address(bits: &[u64], bases: &[u32], size: u32, id: u32) -> Result<u32, Fault> {
    let (rank, kept) = lookup(bits, bases, size, id)?;
    if kept {
        Ok(rank)
    } else {
        Err(Fault::Missing)
    }
}
