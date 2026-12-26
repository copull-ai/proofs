// SPDX-License-Identifier: MIT
// Copyright (c) 2026 Natsuki Yamaguchi
/* Handwritten reference implementation for arithmetic model tests.
   The compiler and harness are trusted for execution. The Lean proof
   does not certify compiler output equivalence, hardware constant-time
   behavior or physical memory erasure. */
#![no_std]
#![forbid(unsafe_code)]

//! SHA-256 on whole bytes. No allocation or external dependencies.
//! Start with Sha256::new, call update for each piece and consume the
//! stream with finalize. A rejected update leaves the stream unchanged.

const IV: [u32; 8] = [
    0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a,
    0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19
];

const K: [u32; 64] = [
    0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5,
    0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
    0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3,
    0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
    0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc,
    0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
    0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7,
    0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
    0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13,
    0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
    0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3,
    0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
    0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5,
    0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
    0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208,
    0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2
];

pub struct Sha256 {
    h: [u32; 8],
    block: [u8; 64],
    lo: u32,
    hi: u32,
}

impl Default for Sha256 {
    fn default() -> Self {
        Self::new()
    }
}

impl Sha256 {
    pub const fn new() -> Self {
        Self { h: IV, block: [0; 64], lo: 0, hi: 0 }
    }

    fn compress(&mut self) {
        let [mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut h] = self.h;
        let mut words = [0u32; 16];
        let mut j = 0usize;
        while j < 64 {
            let i = j & 15;
            if j < 16 {
                let p = i << 2;
                words[i] = u32::from_be_bytes([
                    self.block[p], self.block[p+1], self.block[p+2], self.block[p+3],
                ]);
            } else {
                let x = words[(i+1) & 15];
                let y = words[(i+14) & 15];
                let s0 = x.rotate_right(7) ^ x.rotate_right(18) ^ (x >> 3);
                let s1 = y.rotate_right(17) ^ y.rotate_right(19) ^ (y >> 10);
                words[i] = words[i].wrapping_add(s0)
                    .wrapping_add(words[(i+9) & 15]).wrapping_add(s1);
            }
            let upper = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
            let lower = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
            let ch = (e & f) ^ (!e & g);
            let maj = (a & b) ^ (a & c) ^ (b & c);
            let t1 = h.wrapping_add(upper).wrapping_add(ch)
                .wrapping_add(K[j]).wrapping_add(words[i]);
            let t2 = lower.wrapping_add(maj);
            h = g;
            g = f;
            f = e;
            e = d.wrapping_add(t1);
            d = c;
            c = b;
            b = a;
            a = t1.wrapping_add(t2);
            j += 1;
        }
        let last = [a, b, c, d, e, f, g, h];
        let mut i = 0;
        while i < 8 {
            self.h[i] = self.h[i].wrapping_add(last[i]);
            i += 1;
        }
    }

    /// Accept at most 2^32 - 1 bytes per piece and 2^61 - 1 bytes in total.
    pub fn update(&mut self, mut data: &[u8]) -> bool {
        let n = data.len() as u32;
        if n as usize != data.len() {
            return false;
        }
        let (lo, carry) = self.lo.overflowing_add(n);
        let hi = self.hi + u32::from(carry);
        if hi > 0x1fff_ffff {
            return false;
        }
        let mut pos = (self.lo & 63) as usize;
        self.lo = lo;
        self.hi = hi;
        while let [byte, rest @ ..] = data {
            self.block[pos & 63] = *byte;
            pos += 1;
            if pos == 64 {
                self.compress();
                pos = 0;
            }
            data = rest;
        }
        true
    }

    /// Consume the stream and return 32 bytes in standard digest order.
    pub fn finalize(mut self) -> [u8; 32] {
        let mut pos = (self.lo & 63) as usize;
        self.block[pos] = 128;
        pos += 1;
        if pos > 56 {
            while pos < 64 {
                self.block[pos] = 0;
                pos += 1;
            }
            self.compress();
            pos = 0;
        }
        while pos < 56 {
            self.block[pos] = 0;
            pos += 1;
        }
        let hi = ((self.hi << 3) | (self.lo >> 29)).to_be_bytes();
        let lo = (self.lo << 3).to_be_bytes();
        let mut i = 0;
        while i < 4 {
            self.block[56+i] = hi[i];
            self.block[60+i] = lo[i];
            i += 1;
        }
        self.compress();
        let mut digest = [0u8; 32];
        let mut j = 0;
        while j < 8 {
            let word = self.h[j].to_be_bytes();
            digest[4*j] = word[0];
            digest[4*j+1] = word[1];
            digest[4*j+2] = word[2];
            digest[4*j+3] = word[3];
            j += 1;
        }
        digest
    }
}
