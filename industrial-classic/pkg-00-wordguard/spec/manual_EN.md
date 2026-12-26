# WordGuard · 32-bit comparison, selection and clearing

**Verification scope.** The handwritten C and Rust sources are reference
implementations tested against arithmetic models and test vectors. Replaying a
test relies on the harness, toolchain and execution environment. The Lean
theorems establish arithmetic properties in the model. Equivalence of the
C or Rust compiler output to that model, hardware constant-time execution
and physical erasure of memory remain outside the proof.

**First run.** Obtain the manifest digest through a separate trusted channel. Run these commands from the package root with an ISO C99 compiler (zero Python required). The third command runs the C99 suite under ASan and UBSan. Use synthetic test inputs only.

```sh
./verify.sh --inventory
./verify.sh
cc -std=c99 -D_XOPEN_SOURCE=700 -O2 -Wall -Wextra -Werror src/test.c -o /tmp/wg_test && /tmp/wg_test --sanitize
```

The first command checks the contents. The second verifies all file digests and runs the 6,561-row C99 check (65,610 prefix scans and 32,805 guarded wipes). The third runs the C99 suite with sanitizers. Supply `--manifest` with the expected SHA-256 to pin the manifest.

## Contract

The four inputs a, b, x and y are unsigned 32-bit words. If a and b agree, the mask has all bits set and the result is x. Otherwise the mask is zero and the result is y. For 7, 7, 21, 9 the result is 21. For 7, 6, 21, 9 it is 9. When x equals y, the result alone cannot tell you whether the comparison succeeded.

The array interface takes a public length n in 32-bit words. Starting at x, the scan selects x for an equal prefix of length n, including an empty prefix. It selects y after any mismatch. The specification covers the full range even after a mismatch.

```c
#include "wordguard.h"
uint32_t demo(void) {
    uint32_t a[2] = {7u, 2u};
    const uint32_t b[2] = {7u, 3u};
    const uint32_t v = wg_scan(21u, 9u, a, b, 2u);
    wg_wipe(a, 2u);
    return v;
}
```

The result is 9. The wipe writes zero into both words of `a`. The pure function `wg_erase_word` returns zero and leaves caller storage unchanged. For positive n, supply aligned non-null pointers with contiguous space for n readable or writable words as appropriate. At length zero the C99 and C++20 versions accept null pointers. The two read ranges may overlap. Prevent concurrent changes to the underlying data.

## Edition boundaries

| Edition | Integration check |
|---|---|
| C99 and C++20 | The wipe uses volatile writes. The optional simulation wrapper has four scalar inputs and three outputs. Build it against your own host headers. |
| Safe Rust | scan returns None for unequal lengths. An unobservable ordinary wipe can disappear. On targets with 32-bit atomics, wipe_atomic performs a Relaxed store to each AtomicU32. It provides neither a single atomic transaction for the slice nor synchronization with other threads. |
| Verilog and PLC ST | Assert clear in Verilog or set ClearEn on an enabled PLC call to select zero for the next word. Provide the register enable, timing and mapping to physical I/O. |
| WebAssembly | The wrapper checks integer ranges and counts. Only the selected words of linear memory are written. |

## Interpreting results

See `proof/scope.json` for value-level assertions and `receipts/checks.json` for measurements. Equal outputs, equal paths through the final program and equal physical duration require separate checks. Any observation of ΔC equal to zero applies only to the named image, counting method, public length and measurement conditions. Changes in lengths, addresses, interrupts, caches, power or compiler versions fall outside that observation.

Check the range, retention of the writes and time of completion separately. Registers, copies, logs, caches and backup media are outside the clearing contract. Reassess the final link, actual device writes, peak stack and interrupt budget before integration. The terms of use are in `spec/LICENSE.txt`.
