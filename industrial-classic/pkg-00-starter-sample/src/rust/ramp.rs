// SPDX-License-Identifier: MIT
// Copyright (c) 2026 Natsuki Yamaguchi
/* Handwritten reference implementation for arithmetic model tests.
   The compiler and harness are trusted for execution. The Lean proof
   does not certify compiler output equivalence, hardware constant-time
   behavior or physical memory erasure. */
#![no_std]
#![forbid(unsafe_code)]

//! A one-count limiter with two independent direction permits.
//! Feed the return value back as `previous` on the following call.

/// Zero blocks its direction. Every other permission value enables it.
#[must_use]
pub const extern "C" fn step(previous: u32, target: u32, allow_rise: u32, allow_fall: u32) -> u32 {
    if previous < target {
        previous.wrapping_add((allow_rise != 0) as u32)
    } else if target < previous {
        previous.wrapping_sub((allow_fall != 0) as u32)
    } else {
        previous
    }
}
