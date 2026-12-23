// SPDX-License-Identifier: MIT
// Copyright (c) 2026 Natsuki Yamaguchi
// Pass the bytes of wordguard.wasm. All indices and counts are in 32-bit words.
export async function openWordGuard(bytes) {
    const { instance } = await WebAssembly.instantiate(bytes, {});
    const api = instance.exports;
    const base = api.__heap_base.value >>> 0;
    const view = new DataView(api.memory.buffer, base);
    const capacity = Math.floor(view.byteLength / 4);

    function word(value) {
        if (!Number.isInteger(value) || value < 0 || value > 0xffffffff) {
            throw new RangeError("Expected an unsigned 32-bit word");
        }
        return value;
    }

    function offset(index, count) {
        if (!Number.isInteger(index) || !Number.isInteger(count) ||
            index < 0 || count < 0 || index > capacity || count > capacity - index) {
            throw new RangeError("Word range outside the workspace");
        }
        return 4 * index;
    }

    return Object.freeze({
        capacity,
        equalMask(a, b) {
            return api.wg_equal_mask(word(a), word(b)) >>> 0;
        },
        choose(a, b, x, y) {
            return api.wg_choose(word(a), word(b), word(x), word(y)) >>> 0;
        },
        eraseWord(x) {
            return api.wg_erase_word(word(x)) >>> 0;
        },
        put(index, value) {
            view.setUint32(offset(index, 1), word(value), true);
        },
        get(index) {
            return view.getUint32(offset(index, 1), true);
        },
        scan(x, y, left, right, count) {
            const a = base + offset(left, count);
            const b = base + offset(right, count);
            return api.wg_scan(word(x), word(y), a, b, count) >>> 0;
        },
        wipe(first, count) {
            api.wg_wipe(base + offset(first, count), count);
        },
    });
}
