// SPDX-License-Identifier: MIT
// Copyright (c) 2026 Natsuki Yamaguchi
// SHA-256 for whole bytes. Use one workgroup per dispatch.
// Word 0 gives the byte count for main or the block count for compress_stream.
// Subsequent words contain bytes in little-endian memory order.
// Each of the eight chaining words is a numerical u32 in digest order.
@group(0) @binding(0) var<storage, read> source: array<u32>;
@group(0) @binding(1) var<storage, read_write> chain: array<u32, 8>;

const IV = array<u32, 8>(
    0x6a09e667u, 0xbb67ae85u, 0x3c6ef372u, 0xa54ff53au,
    0x510e527fu, 0x9b05688cu, 0x1f83d9abu, 0x5be0cd19u
);
const K = array<u32, 64>(
    0x428a2f98u, 0x71374491u, 0xb5c0fbcfu, 0xe9b5dba5u,
    0x3956c25bu, 0x59f111f1u, 0x923f82a4u, 0xab1c5ed5u,
    0xd807aa98u, 0x12835b01u, 0x243185beu, 0x550c7dc3u,
    0x72be5d74u, 0x80deb1feu, 0x9bdc06a7u, 0xc19bf174u,
    0xe49b69c1u, 0xefbe4786u, 0x0fc19dc6u, 0x240ca1ccu,
    0x2de92c6fu, 0x4a7484aau, 0x5cb0a9dcu, 0x76f988dau,
    0x983e5152u, 0xa831c66du, 0xb00327c8u, 0xbf597fc7u,
    0xc6e00bf3u, 0xd5a79147u, 0x06ca6351u, 0x14292967u,
    0x27b70a85u, 0x2e1b2138u, 0x4d2c6dfcu, 0x53380d13u,
    0x650a7354u, 0x766a0abbu, 0x81c2c92eu, 0x92722c85u,
    0xa2bfe8a1u, 0xa81a664bu, 0xc24b8b70u, 0xc76c51a3u,
    0xd192e819u, 0xd6990624u, 0xf40e3585u, 0x106aa070u,
    0x19a4c116u, 0x1e376c08u, 0x2748774cu, 0x34b0bcb5u,
    0x391c0cb3u, 0x4ed8aa4au, 0x5b9cca4fu, 0x682e6ff3u,
    0x748f82eeu, 0x78a5636fu, 0x84c87814u, 0x8cc70208u,
    0x90befffau, 0xa4506cebu, 0xbef9a3f7u, 0xc67178f2u
);
var<private> state: array<u32, 8>;
var<private> w: array<u32, 16>;

fn rr(x: u32, n: u32) -> u32 {
    return (x >> n) | (x << (32u - n));
}

fn load_block(b: u32) {
    for (var i = 0u; i < 16u; i++) {
        let x = source[1u + (b << 4u) + i];
        w[i] = (x << 24u) | ((x & 0x0000ff00u) << 8u)
             | ((x & 0x00ff0000u) >> 8u) | (x >> 24u);
    }
}

fn compress() {
    var a = state[0];
    var b = state[1];
    var c = state[2];
    var d = state[3];
    var e = state[4];
    var f = state[5];
    var g = state[6];
    var h = state[7];
    for (var j = 0u; j < 64u; j++) {
        let i = j & 15u;
        if (j >= 16u) {
            let x = w[(i + 1u) & 15u];
            let y = w[(i + 14u) & 15u];
            let s0 = rr(x, 7u) ^ rr(x, 18u) ^ (x >> 3u);
            let s1 = rr(y, 17u) ^ rr(y, 19u) ^ (y >> 10u);
            w[i] = w[i] + s0 + w[(i + 9u) & 15u] + s1;
        }
        let t1 = h + (rr(e, 6u) ^ rr(e, 11u) ^ rr(e, 25u))
            + ((e & f) ^ ((~e) & g)) + K[j] + w[i];
        let t2 = (rr(a, 2u) ^ rr(a, 13u) ^ rr(a, 22u))
            + ((a & b) ^ (a & c) ^ (b & c));
        h = g; g = f; f = e; e = d + t1;
        d = c; c = b; b = a; a = t1 + t2;
    }
    state[0] += a; state[1] += b; state[2] += c; state[3] += d;
    state[4] += e; state[5] += f; state[6] += g; state[7] += h;
}

// One-shot entry. The final block or pair of blocks is padded here.
@compute @workgroup_size(1)
fn main(@builtin(global_invocation_id) id: vec3<u32>) {
    if (any(id != vec3<u32>(0u))) { return; }
    let n = source[0];
    if (n > 0xffffffb7u || ((n + 3u) >> 2u) > arrayLength(&source) - 1u) { return; }
    state = IV;
    let full = n >> 6u;
    let count = full + select(1u, 2u, (n & 63u) >= 56u);
    for (var b = 0u; b < count; b++) {
        if (b < full) {
            load_block(b);
        } else {
            for (var i = 0u; i < 16u; i++) {
                var value = 0u;
                for (var k = 0u; k < 4u; k++) {
                    let pos = (b << 6u) + (i << 2u) + k;
                    var octet = select(0u, 128u, pos == n);
                    if (pos < n) {
                        let x = source[1u + (pos >> 2u)];
                        octet = (x >> ((pos & 3u) << 3u)) & 255u;
                    }
                    value = (value << 8u) | octet;
                }
                w[i] = value;
            }
            if (b + 1u == count) {
                w[14] = n >> 29u;
                w[15] = n << 3u;
            }
        }
        compress();
    }
    chain = state;
}

// Streaming entry. Initialize chain once to IV. Supply complete blocks,
// including the final padding and the 64-bit big-endian bit length.
@compute @workgroup_size(1)
fn compress_stream(@builtin(global_invocation_id) id: vec3<u32>) {
    if (any(id != vec3<u32>(0u))) { return; }
    let blocks = source[0];
    if (blocks > ((arrayLength(&source) - 1u) >> 4u)) { return; }
    state = chain;
    for (var b = 0u; b < blocks; b++) {
        load_block(b);
        compress();
    }
    chain = state;
}
