// SPDX-License-Identifier: MIT
// Copyright (c) 2026 Natsuki Yamaguchi
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { openRamp } from "./ramp.mjs";

const bytes = readFileSync(new URL("ramp.wasm", import.meta.url));
const mod = new WebAssembly.Module(bytes);
assert.deepEqual(WebAssembly.Module.imports(mod), []);
const step = await openRamp(bytes);
for (const bad of [-1, 2**32, 1.5, NaN, Infinity, true, "3", undefined]) {
    for (let i = 0; i < 4; ++i) {
        const input = [0, 1, 2, 3];
        input[i] = bad;
        assert.throws(() => step(...input), RangeError);
    }
}
const results = [];
let previous;
for (const line of readFileSync(0, "ascii").trimEnd().split("\n")) {
    const tokens = line.split(" ");
    assert.equal(tokens.length, 5);
    const [reset, a, b, c, d] = tokens.map(word => Number.parseInt(word, 16));
    assert.ok(reset === 0 || reset === 1);
    if (reset === 1) previous = a;
    assert.equal(previous, a);
    previous = step(previous, b, c, d);
    results.push(previous.toString(16).padStart(8, "0"));
}
process.stdout.write(results.join("\n") + "\n");
