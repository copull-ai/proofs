// SPDX-License-Identifier: MIT
// Copyright (c) 2026 Natsuki Yamaguchi
/* Handwritten reference implementation for arithmetic model tests.
   The compiler and harness are trusted for execution. The Lean proof
   does not certify compiler output equivalence, hardware constant-time
   behavior or physical memory erasure. */
#![no_std]
#![forbid(unsafe_code)]

//! Selection on unsigned words with safe slice operations.

/// Return all ones on equality, zero otherwise.
#[must_use]
pub const extern "C" fn equal_mask(a: u32, b: u32) -> u32 {
    let d = a ^ b;
    let low = (d | (d >> 16)) & 65535;
    let half = low.wrapping_sub(1) >> 16;
    half | (half << 16)
}

/// Return x on equality and y otherwise.
#[must_use]
pub const extern "C" fn choose(a: u32, b: u32, x: u32, y: u32) -> u32 {
    y ^ ((x ^ y) & equal_mask(a, b))
}

/// Return zero without modifying the caller's storage.
#[must_use]
pub const extern "C" fn erase_word(_x: u32) -> u32 {
    0
}

/// Return None for different public lengths. Empty equal slices yield Some(x).
#[must_use]
#[inline(never)]
pub fn scan(x: u32, y: u32, mut a: &[u32], mut b: &[u32]) -> Option<u32> {
    if a.len() != b.len() {
        return None;
    }
    let mut state = x;
    while let ([left, more_a @ ..], [right, more_b @ ..]) = (a, b) {
        state = choose(*left, *right, state, y);
        a = more_a;
        b = more_b;
    }
    Some(state)
}

/// Produce an all-zero slice. These ordinary stores may be optimized away
/// if their result is unobservable. The optimization hint aims to avoid a
/// library call. It does not guarantee a store or physical erasure.
#[inline(never)]
pub fn wipe(mut words: &mut [u32]) {
    while let [word, rest @ ..] = words {
        *word = core::hint::black_box(0u32);
        words = rest;
    }
}

/// Store zero to each 32-bit atomic in order, with compiler fences at both ends.
/// The stores are relaxed. The compiler fences do not synchronize threads.
/// To rely on zero values after return, exclude competing writers.
/// The whole slice is not one atomic transaction. This cannot clear copies,
/// force a cache flush or guarantee physical erasure.
#[cfg(target_has_atomic = "32")]
#[inline(never)]
pub fn wipe_atomic(words: &[core::sync::atomic::AtomicU32]) {
    use core::sync::atomic::{compiler_fence, Ordering};
    compiler_fence(Ordering::SeqCst);
    for word in words {
        word.store(0, Ordering::Relaxed);
    }
    compiler_fence(Ordering::SeqCst);
}
