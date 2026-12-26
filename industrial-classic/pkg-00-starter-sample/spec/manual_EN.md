# One-count rate limiter

**Verification scope.** The handwritten C and Rust sources are reference
implementations tested against arithmetic models and test vectors. Replaying a
test relies on the harness, toolchain and execution environment. The Lean
theorems establish arithmetic properties in the model. Equivalence of the
C or Rust compiler output to that model, hardware constant-time execution
and physical erasure of memory remain outside the proof.

Use this function to move a digital setpoint toward a target in whole counts. Call it once per update. Keep the returned code and supply it as the first argument on the next call.

```c
#include "c99/word.h"

int main(void) {
    uint32_t x = 10;
    x = trism_word(x, 13, 1, 0);  /* 11 */
    x = trism_word(x, 13, 0, 1);  /* 11, rise blocked */
    x = trism_word(x,  9, 0, 2);  /* 10 */
    x = trism_word(x,  9, 0, 2);  /*  9 */
    return x != 9u;
}
```

Save the example as `example.c` in a separate working directory. From there, set `pkg` to the absolute path of the unpacked package. Run `cc -std=c99 -I"$pkg/src" example.c "$pkg/src/c99/word.c" -o example` and then `./example`. A successful run returns 0.

## Input contract

All four inputs and the result are unsigned 32-bit integers. The arguments in order are previous code, target, rise permission and fall permission. Zero blocks a direction. Every other value permits it. The permission magnitude has no effect on speed.

- Below target, add one if rise is permitted. Above target, subtract one if fall is permitted. Otherwise hold.
- The result stays between the old code and the target. For a constant target and both directions enabled, first arrival takes exactly the absolute difference in calls. A blocked direction can delay arrival indefinitely.
- The code has no clock, reset or hidden state. Initialize it externally. All 2³² states are distinguishable because zero permissions return the previous code. No codes are reserved. Earlier commands cannot generally be recovered.
- For signed counts from −2³¹ to 2³¹−1, add 2³¹ before calling and subtract 2³¹ after reading. Use a signed 64-bit intermediate and keep the permissions unsigned. The pure-C99 oracle (`src/oracle.c`) checks the unsigned clamping projection directly.

Strict direction checks keep the selected result in range. The Rust wrapping operations receive only 0 or 1. Unselected Verilog candidates may truncate at a rail. The output remains exact. The calculation uses no division.

## Entry points

| Form | Entry and integration |
| --- | --- |
| C99 | Include `src/c99/word.h` and link `src/c99/word.c`. Call `trism_word`. |
| C++20 | Include `src/cpp20/ramp.hpp`. Call `ramp::step`. Optional `rampstep.cpp` uses four scalar uint32 Simulink inputs. Feed the output back through a Unit Delay. |
| Rust | Build `src/rust/ramp.rs` as crate `ramp`. Call `ramp::step`. The library uses `no_std` and forbids unsafe code. |
| PLC | Call `RampStep` from `src/plc/ramp.st` with four UDINT values. Store the result between scans. |
| Verilog | Instantiate `trism_word` from `src/rtl/word.v`. Connect `a,b,c,d` in argument order and register `y` externally. |
| Wasm | Import `openRamp` from `src/wasm/ramp.mjs`. Call `const step = await openRamp(bytes)` with the supplied module bytes. The wrapper returns an unsigned number. |

## Run the checks

Run `./verify.sh` from the package root with an ISO C99 compiler (zero Python required) to check the file inventory and compare all 85,592 rows against the exact integer clamping oracle (`src/oracle.c`). Keep the package unchanged. To run the standalone C99 test harness directly (optionally with `--sanitize` for ASan and UBSan), run `cc -std=c99 -D_XOPEN_SOURCE=700 -O2 -Wall -Wextra -Werror src/test.c -o /tmp/ramp_test && /tmp/ramp_test --sanitize`.

The tests cover source behavior, translated code and named models. The Simulink host, physical devices, sampling jitter and plant response remain untested. Branches may depend on the input. No fixed execution time is guaranteed.
