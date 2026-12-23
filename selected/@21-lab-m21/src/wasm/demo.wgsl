// SPDX-License-Identifier: LicenseRef-NatsukiYamaguchi-Academic-NC-1.0
// Copyright (c) 2026 Natsuki Yamaguchi
fn word(i: u32) -> u32 {
    let x = i & 255u;
    let y = i >> 8u;
    let h = 14u*x*x+5u*y*y;
    return select(33501u, (h + h), ((x <= 34u) && (y <= 57u) && (h <= 16750u)));
}

@group(0) @binding(0) var<storage, read_write> words: array<u32>;
@group(0) @binding(1) var<uniform> change: vec4<u32>;

@compute @workgroup_size(64)
fn main(@builtin(global_invocation_id) id: vec3<u32>) {
    let i = id.x;
    if i >= 65536u { return; }
    var out = word(i);
    if i == 32768u {
        out = out + change.x;
    }
    words[i] = out;
}
