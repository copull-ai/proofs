// SPDX-License-Identifier: MIT
// Copyright (c) 2026 Natsuki Yamaguchi
import assert from "node:assert/strict";
import { readFile } from "node:fs/promises";
import { createInterface } from "node:readline";
import { openWordGuard } from "./wordguard.mjs";

const bytes = await readFile(new URL("wordguard.wasm", import.meta.url));
const mod = new WebAssembly.Module(bytes);
assert.deepEqual(WebAssembly.Module.imports(mod), []);
const api = await openWordGuard(bytes);
assert.ok(api.capacity >= 16);
const last = api.capacity - 1;
api.put(last, 0xffffffff);
assert.equal(api.get(last), 0xffffffff);
api.wipe(last, 1);
assert.equal(api.get(last), 0);
api.wipe(api.capacity, 0);
assert.equal(api.scan(17, 73, api.capacity, api.capacity, 0), 17);
for (const bad of [-1, 0.5, 4294967296, NaN, Infinity]) {
    assert.throws(() => api.put(0, bad), RangeError);
    assert.throws(() => api.wipe(0, bad), RangeError);
}
assert.throws(() => api.wipe(last, 2), RangeError);
assert.throws(() => api.scan(17, 73, 0, last, 2), RangeError);

function hex(value) {
    return value.toString(16).padStart(8, "0");
}

let row = 0;
const input = createInterface({ input: process.stdin, crlfDelay: Infinity });
for await (const line of input) {
    const values = line.split(" ").map(w => Number.parseInt(w, 16));
    const [a, b, x, y] = values;
    const k = row % 5;
    for (let j = 0; j < 4; ++j) {
        api.put(j, values[j]);
        const bit = (j === k) ? 1 << (row % 32) : 0;
        api.put(4 + j, (values[j] ^ bit) >>> 0);
    }
    const original = [0x13579bdf, ...values, 0x2468ace0];
    for (let n = 0; n <= 4; ++n) {
        assert.equal(api.scan(x, y, 0, 4, n), k < n ? y : x);
        assert.equal(api.scan(x, y, 0, 0, n), x);
        original.forEach((v, j) => api.put(8 + j, v));
        api.wipe(9, n);
        original.forEach((v, j) => assert.equal(api.get(8 + j), j > 0 && j <= n ? 0 : v));
    }
    console.log(hex(api.equalMask(a, b)), hex(api.choose(a, b, x, y)), hex(api.eraseWord(x)));
    ++row;
}
