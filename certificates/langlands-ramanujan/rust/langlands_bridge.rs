/*
 * SPDX-License-Identifier: LicenseRef-NatsukiYamaguchi-Academic-NC-1.0
 * Copyright (c) 2026 Natsuki Yamaguchi. "Copull"
 * https://copull.ai
 * https://github.com/copull-ai/proofs
 * Academic noncommercial use only. No patent license is granted.
 */

#![no_std]
#![forbid(unsafe_code)]

//! Allocation-free mirrors of the two integer transitions.
//! All arguments are untrusted words. State is returned by value.

/// Pack a conjugated cell and carry the even quadratic sign at level five.
/// An out-of-range digit clears the cell and retains the incoming sign.
/// This operation checks the digit bounds only.
#[inline(never)]
pub extern "C" fn packet_step(state: u64, n: u64, a: u64, b: u64, q: u64, d: u64) -> u64 {
    let sign = state & (1_u64 << 63);
    if n > 255 || a >= n || b >= n || q >= n || d >= n {
        return sign;
    }
    let flip = n == 5 && matches!(d, 2 | 3);
    let cell = a | n << 8 | (b * n) << 16 | (q * n) << 32 | d << 48;
    cell | (sign ^ (u64::from(flip) << 63))
}

/// A rejected stream stays rejected for every subsequent row.
pub const REJECT: u64 = 1_u64 << 32;

/// Check both quotient witnesses and advance the product by the unit d.
/// At n = 1 all six variable digits must be zero.
/// Each product plus a digit is at most (2^32 - 1) * 2^32.
#[inline(never)]
pub extern "C" fn unit_product_step(w: u64, n: u64, d: u64, u: u64, k: u64, q: u64, y: u64) -> u64 {
    if n >= REJECT || w >= n || d >= n || u >= n || k >= n || q >= n || y >= n {
        return REJECT;
    }
    if d * u + n == k * n + 1 && d * w == y + q * n {
        y
    } else {
        REJECT
    }
}
