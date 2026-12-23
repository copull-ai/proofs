# WordGuard verification report

All six implementations returned the expected mask, selected word and erased
value on the same 6,561 inputs. The Verilog miter also ruled out mismatches
against its specification over all combinations of its 129 input bits. The results below
distinguish value checks, simulated instructions and generated code.

## What the outputs mean

Each input is an unsigned 32-bit word. When `a == b`, the mask is
`0xffffffff` and selection returns `x`. Otherwise the mask is zero and
selection returns `y`. The erase value is zero. Obtaining that value leaves
the caller's storage unchanged.

A scan starts at `x`. Each matching pair preserves the current value.
The first mismatch selects `y`, which then persists. An empty scan returns
`x`. To recover a match flag from the returned value alone, use distinct
alternatives. For example, `x = y = 7` gives 7 even on a mismatch. Rust
returns `None` if the two public lengths differ.

The C, C++ and Rust word arithmetic folds the upper and lower halves of
`a XOR b` together by OR. The lower 16 bits of that result form a value
from 0 through 65,535. Only a zero value wraps to `0xffffffff` when one
is subtracted modulo 2^32. Replicating the high half gives the mask.

## Repeat the public checks

Run commands from the package root. The default checks need Python 3 and
a C99 compiler. The first command runs the host C test. The second checks
the recorded file hashes and runs the same test. Use an independently
authenticated package manifest to establish provenance.

```sh
python3 -ISB src/test.py
python3 -ISB src/recheck.py
```

With a C++20 compiler, Rust supporting edition 2024 and 32-bit atomics,
Node.js, Icarus Verilog, MatIEC and Yosys on PATH, set `IEC_INCLUDE` to
the MatIEC directory containing the C runtime headers. The store diagnostic
recognizes specific x86-64 ELF patterns using GCC, G++ and GNU objdump.

```sh
python3 -ISB src/recheck.py --all --iec-include "$IEC_INCLUDE" --stores --miter
python3 -ISB src/test.py --suite c99 cpp20 --sanitize
```

Use `--suite` to run a subset of the six value checks. Add `--out` with
a fresh directory to `src/test.py` or `src/stores.py` to retain local
artifacts. A different compiler can change the emitted assembly. Inspect
unrecognized patterns before drawing conclusions. A different Yosys build
can encode the same question differently. The miter check reports whether
both CNF files match the recorded bytes.

Rebuild the WebAssembly module with Clang and LLD. The byte comparison
used version 23.1.1 of both tools. The module has zero imports, a fixed
131,072-byte memory and 16,384 workspace words above its heap base.

```sh
python3 -ISB src/wasm/build.py rebuilt.wasm
python3 -ISB src/recheck.py --rebuild
```

The build script defaults to `clang` and `wasm-ld`. Specify the same
`--clang` and `--linker` options on both commands to select different tools.
The first command requires an unused destination.

## Measurements

- `functions.json` records the software, RTL and PLC checks. C99, C++20,
  Rust and Wasm each passed 65,610 prefix checks and 32,805 guarded wipes.
  Rust passed a further 32,805 atomic wipes. PLC and RTL each exercised
  13,122 clear states. The optional S-function ran against a local API
  stand-in. Vendor SDK integration and a physical PLC remain untested.
- `cpu.json` contains 2,401 selection checks per language and target.
  The table gives entry symbol bytes and observed instructions per call,
  separated by a slash. AVR8 includes one entry jump in its instruction
  count. Byte counts include any literal data within the symbol.

| Target | C99 | C++20 | Rust |
| --- | ---: | ---: | ---: |
| ATmega328P | 140 / 71 | 68 / 35 | 68 / 35 |
| Cortex-M0 | 28 / 14 | 28 / 14 | 36 / 15 |
| Cortex-M4 | 32 / 11 | 32 / 11 | 36 / 13 |
| RV32IM | 56 / 14 | 56 / 14 | 56 / 14 |

Each tested selection image followed one instruction path across the
sample. AVR8 C++20 uses Clang 20.1.2. The table uses Cortex-M3 compatible
Rust code on M4. The default M4 Rust build uses PKHTB, outside the local
model. QEMU alone checked its original image on 2,401 rows.

- `optimization.json` compares four C99 optimization settings on each CPU.
  Cortex-M0 at `-Os` takes 26 entry bytes and 13 instructions in these runs.
  AVR8 at `-O0` required relinking the unchanged mask and choice sections.
  The full image contains an unsupported NOP in the unused wipe routine.
- `ranges.json` records 34 groups of 256 simulated calls. Some AVR8 static
  stack walks were incomplete. Those groups include observed bounds only.
- `stores.json` records optimized x86-64 assembly and CPU observations. Over
  256 four-word wipes per build, AVR8 executed 4,096 destination byte stores.
  Each other CPU executed 1,024 destination word stores. The probes also
  verified the zero values and preservation of both guards.
- `rustlinks.json` records 60 single-entry link attempts. All 57 successful
  links had no unresolved symbols. Three level-0 atomic builds retained
  panic-formatting dependencies from generic memory-order checks.
- `miter.json` records two Yosys SAT questions. Independent C99 and Python
  checks replayed the LRAT proof of the positive case. A separate Lean
  check covered its full CNF. Reversing the expected selection produced a
  satisfying assignment. Verilog translation remains a trusted step.
- `sm75.json` covers two matching builds per scalar entry and 2,401 sample
  rows per entry in a PTX interpreter. There was no physical device run.
- `model.json` describes preliminary checks on a separate mathematical
  model. Its statements cover arbitrary prefix lengths and return values.
  The language implementations have their own distinct evidence.

## Limits of erasure and control-flow evidence

C99 and C++ write the requested range through a volatile pointer. Rust
ordinary wipe uses a `black_box` optimization hint that cannot guarantee
retained writes. Rust atomic wipe requires 32-bit atomic support and
uses relaxed stores with compiler fences. Exclude competing writers.
The operation provides no slice-wide atomic transaction. PLC and RTL
provide a clear-controlled value for storage managed by the caller.

These tests do not establish physical erasure, removal of other copies,
cache or register clearing, instruction timing, or behavior under every
compiler and optimization. The public scripts repeat the host, build and
Yosys tests. Hashes of the separate simulation and proof records identify
the evidence used for this report. Their specialized runners and full
traces are outside this source package.
