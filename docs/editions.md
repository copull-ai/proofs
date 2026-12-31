# Guide to the archived editions

The archive has 63 edition directories. The name of a subject gives
context. Read `proof/scope.json` for a summary and the Lean sources
for the precise statements. For an executable example, start with
`spec/manual_EN.md`. German and Japanese manuals accompany the packages.

## Minimal algebraic and structural examples

| Example | What it demonstrates | Boundary |
| --- | --- | --- |
| [P01](../physics/P01-lab-p01/spec/manual_EN.md) | Clip two amplitudes and compute the change in two weighted sums of squares. | A discrete two-mode calculation for one clipping step. |
| [Selected 16](../selected/@16-lab-m16/proof/Argument.md) | Recover a 64-bit input from its double modulo $2^{64}$ and the lost high bit. | A reconstruction identity with one extra bit of information. |
| [Selected 18](../selected/@18-lab-m18/proof/Argument.md) | Require equality and positive radius, and distinguish contact codes. | A local predicate on words. It gives no global geometric optimum. |
| [Selected 12](../selected/@12-lab-m12/spec/manual_EN.md) | Read a group and marker bit for each of nine positions. Positions can share a label. | The larger proof about bases in dimension six is [a separate file](../pure-math/proof/TaoS6MubCore.lean#L6969). |

The [physics](../physics/) and [selected](../selected/) directories also
contain larger developments. For example, [R65](../selected/@20-lab-m20/proof/R65.lean#L22241)
contains a fixed point and spectral estimates in its completed series
space. The accompanying integer radius update demonstrates only a part
of the result.

## Reference implementations and the trusted computing base

The [implementation examples](../industrial-classic/) include handwritten
C and Rust. They are tested against the stated arithmetic models, vectors
and other implementations. For an executable result, the reference code,
drivers, test data, compiler, linker and target are part of what one trusts.
The Lean theorems concern the mathematical definitions inside their files.

* **Streaming a digest.** [The model](../industrial-classic/pkg-00-sha256-stream/proof/scope.json)
  concerns word and bit computations through the eight output words, using
  the constants in the file. The [C](../industrial-classic/pkg-00-sha256-stream/src/c99/sha256.c)
  and [Rust](../industrial-classic/pkg-00-sha256-stream/src/rust/sha256.rs)
  references have separate tests. Constant derivation and byte serialization
  are outside the arithmetic theorem.
* **Comparison, selection and clearing.** [The model](../industrial-classic/pkg-00-wordguard/proof/scope.json)
  describes returned values, prefix behavior and which indexed values
  become zero. [C](../industrial-classic/pkg-00-wordguard/src/c99/wordguard.c)
  and [Rust](../industrial-classic/pkg-00-wordguard/src/rust/wordguard.rs)
  implementations have example and vector tests.
* **Rate limiter.** [The model](../industrial-classic/pkg-00-starter-sample/proof/scope.json)
  describes the value at update indices. A plant and the timing of its
  controller require separate models.

None of these Lean results proves semantic equivalence of the C or Rust
compiler output, constant-time execution on hardware, or physical memory
erasure. A test of stored values cannot rule out residual copies.

## Replaying a package

For example, from a checkout on Linux run

```sh
(cd industrial-classic/pkg-00-wordguard && ./verify.sh)
./scripts/recheck.sh industrial-classic/pkg-00-wordguard
```

The first command checks the inventory and runs the default C99 test.
The second audits the Lean file and checks the public theorem export.
See the [toolchain instructions](../README.md#reproduce-the-lean-checks).
Other recorded tools, targets, timing runs and hardware measurements
are outside these two commands.

## Interpreting records

[Version 0.26](https://github.com/copull-ai/proofs/tree/6841051fb583596aa56b5c671d104d9f3c039cc5)
preserves the source images and original measurements from before the
license and documentation changes. In `receipts/checks.json` the `basis`
digests identify the current files. Where those bytes changed, the
`provenance` field identifies the corresponding original digests.
Archived module receipts retain their original scope, elaboration mode
and counts. The current workflow checks the distributed sources afresh.

Some archived proofs have local elaboration options. The additional
source-style checks applied to the new certificates and pure mathematics
collection have a different scope. The axiom audit includes every module
constant in all three groups of archived editions.

## Interface changes in version 0.38

The packaged records use the public schema prefix `copull-`. The C
rate-limiter routine and WebAssembly export are named `copull_word`.
Callers should use the current header or the [JavaScript wrapper](../industrial-classic/pkg-00-starter-sample/src/wasm/ramp.mjs).
The simulation block is [sf_copull_word](../industrial-classic/pkg-00-starter-sample/src/simulation/HOWTO.md).
Some names in the historical Lean examples also changed. Use the
source names and hashes from the same revision as the verifier.
The [previous edition](https://github.com/copull-ai/proofs/tree/630c1c4320202f2bc55de98368ee5420284cdb68)
retains its own spellings and provenance records.

The 21 [EPFL proof files](../certificates/epfl/README.md) now use the
`.rup` suffix. The clause numbers and ordered positive hints are byte
identical to version 0.37. Use the current [verification script](../certificates/epfl/verify.sh)
to locate them. The [11 compressed proofs](../certificates/epfl-mig/README.md)
use `.rup.gz`. Both the compressed bytes and the decompressed clauses are
unchanged. The short format descriptions for the two controller
records refer to the same positive-hint procedure.

For source-to-source comparison, the rocket landing proof now exports
`GFold.common_velocity_estimate`. The Fourier bound uses
`single_term_bound` and the sixth-order matrix proof names the first
coordinate `embedCode_first_coordinate`. Each revised source is identified
by its own digest. The previous edition remains in the parent commit.

The host harnesses test the same input protocols as the optional controller
programs. Use the corresponding C99 reference source at link time. The
WebAssembly checks use Node.js and accept the same hexadecimal vectors.

For a controller build, define `COPULL_USE_MATIEC` when compiling the
controller harness with the generated headers and `POUS.c`. The default
host path supplies test vectors and a reference schedule. A device
measurement requires a separate target run. The simulation callbacks
use the SDK under `MATLAB_MEX_FILE`. The program-memory access path
requires an ATmega328P build.
