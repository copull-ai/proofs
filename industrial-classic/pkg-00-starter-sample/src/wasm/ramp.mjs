// SPDX-License-Identifier: MIT
// Copyright (c) 2026 Natsuki Yamaguchi
// Pass the bytes of ramp.wasm. WebAssembly returns i32, so recover all 32 bits.
export async function openRamp(bytes) {
    const { instance } = await WebAssembly.instantiate(bytes, {});
    function word(value) {
        if (!Number.isInteger(value) || value < 0 || value > 0xffffffff) {
            throw new RangeError("Expected an unsigned 32-bit integer");
        }
        return value;
    }
    return function step(previous, target, rise, fall) {
        const result = instance.exports.copull_word(
            word(previous), word(target), word(rise), word(fall)
        );
        return result >>> 0;
    };
}
