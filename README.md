# Lean formalizations and exact certificates

**Version 0.27 · Lean 4.36.0** · [Verification workflow](.github/workflows/verify-zero-axiom.yml) · [Catalogue](CATALOGUE_MANIFEST.json) · [Licenses](LICENSE)

This collection contains standalone Lean proofs and reproducible finite
calculations. Each proof file states its own definitions and hypotheses.
The files have no explicit imports and use Lean's implicit `Init` prelude.
We check all module constants for axiom dependencies. For the new
certificates and the [pure mathematics collection](pure-math/), CI also
replays the public theorem closures in the independent Rust kernel
`nanoda_bin`.

## New certificates

| Result | Where to start | Scope |
| --- | --- | --- |
| [Hadamard matrices of orders 2396 and 2572](certificates/hadamard/) | [2396](certificates/hadamard/proof/Hadamard2396.lean#L2451) · [2572](certificates/hadamard/proof/Hadamard2572.lean#L2210) | Lean checks the arrays of Robert Hanson and K. Kumar and proves existence and the row Gram identities over any commutative ring. Order 2676 is outside their scope. |
| [Barnard–Steinerberger autocorrelation bound](certificates/autocorrelation/) | [Witness](certificates/autocorrelation/witness.json) · [Lean theorem](certificates/autocorrelation/proof/BarnardSteinerbergerLBChecked.lean#L2043) · [Bernstein replay](certificates/autocorrelation/verify_1c_bernstein_and_smoothing.py) | A continuous probability density gives a strict improvement of more than $2.63\times10^{-44}$ over [Du's stated bound](https://github.com/teorth/optimizationproblems/pull/1438). Lean proves a finite polynomial certificate. The integral and smoothing argument is written out separately. |

The exact 79-place lower bound for [problem 1c](https://github.com/teorth/optimizationproblems/blob/ad40c0f897cec38762d6f4980717d9ea52bd9bce/constants/1c.md) is

```text
0.4103781957225154566209597054434251857438050263112890056497048678810129421334635
```

These digits specify a rational witness threshold. They give no matching
upper bound. A quick check of all 71 Bernstein subintervals needs only
Python 3.10+ and its standard library.

```sh
python3 -IB certificates/autocorrelation/verify_1c_bernstein_and_smoothing.py
```

## Other proofs to read

* **Mutually unbiased bases in dimension six.** The
  [Tao $S_6$ proof](pure-math/proof/TaoS6MubCore.lean#L6969) excludes a
  third basis through the indicated orbit. The
  [Grassl $F_6$ proof](pure-math/proof/GrasslF6MubCore.lean#L7113)
  excludes a fourth basis through the Fourier matrix class. Both files
  construct examples of their ordered fields. Connections to Mathlib
  `ℝ` and `ℂ`, and the general two-parameter Fourier family, are outside
  these results.
* **Directed tori.** [Knuth's cycle problem](pure-math/proof/Knuth.lean#L6016)
  has a decomposition into three Hamiltonian cycles exactly for $m\ge3$
  among $m\ge2$. The [catalogue](pure-math/#finite-constructions)
  credits earlier formal proofs.
* **Renormalization.** [R65](selected/@20-lab-m20/proof/R65.lean#L22241)
  constructs a normalized fixed point, encloses a spatial scale and an
  expanding eigenvalue, and bounds a Schur quotient in the file's
  completion of a series space.
* **A short example.** [E1033](pure-math/proof/E1033.lean#L28)
  gives a 23-vertex counterexample to a triangle degree-sum threshold.

For development measurements and a balanced representation of large
integers, see [Checking large certificates in Lean and nanoda](docs/lean4-nanoda-large-certificate-engineering.md).

## Reproduce the Lean checks

On x86-64 Linux, use Bash, a C99 compiler, standard POSIX tools and the
[official Lean 4.36.0 binary release](https://github.com/leanprover/lean4/releases/tag/v4.36.0).
With [elan](https://github.com/leanprover/elan) on the path, run
`elan toolchain install leanprover/lean4:v4.36.0` once. The checked-in
[toolchain file](lean-toolchain) selects that release. Its Linux distribution
includes `leanchecker`, `leanexport` (lean4export 3.1.0) and
[`nanoda_bin` 0.4.17](https://github.com/ammkrn/nanoda_lib/tree/4c544ed4099c8227f07d5de77ad1e69fb0740a27).
No separate Rust build or Mathlib download is required.

From a checkout, the command for **all three new Lean files** is

```sh
./scripts/recheck.sh
```

The default is serial. Allow several minutes, at least 16 GiB of RAM
and a stack hard limit that allows 128 MiB. For a smaller first test use
`./scripts/recheck.sh physics/P01-lab-p01`. To check a different set, run

```sh
./scripts/recheck.sh --strict-lexical --elegance pure-math
./scripts/recheck.sh --all
```

The second command includes the archive and can take hours. The
[driver](scripts/verify_zero_axiom.c) runs Lean with one thread and
synchronous elaboration, `leanchecker --fresh` and an axiom audit of
**every module constant**, including generated declarations. It enumerates
public theorems from the compiled environment. The [export step](scripts/check_export.sh)
checks the tool versions, exports the transitive closure of those theorems
and requires `nanoda_bin` to accept it with `permitted_axioms = []`.
The number of named entry points, the module constant count and the
number of declarations in the export measure different things.

CI applies the external replay to the 32 files in `certificates/` and
`pure-math/`. The 63 archived editions also receive the full module axiom
audit and `leanchecker` in CI. The optional `--all` command additionally
requests external replay for these editions. Counts and measurements
retained from earlier revisions are identified in the records.

## Archive and implementation examples

The repository has 101 Lean files with 99 distinct file digests. Shared
material and variants mean that these counts measure files, not results.
The [edition guide](docs/editions.md) describes the small examples,
the supported tests and their limits.

* [Pure mathematics](pure-math/) contains 29 proofs, a topic index and
  seven C99 companions. The [handwritten scalar adapter](pure-math/c99/scalar_shim.h)
  belongs to the trusted computing base for running those companions.
* [Selected editions](selected/) and [physics](physics/) include minimal
  algebraic and structural examples alongside longer developments. A
  package's `proof/scope.json` and theorem statements specify its reach.
* [Reference implementations](industrial-classic/) include handwritten
  C and Rust. The model proofs do not establish compiler-output
  equivalence, hardware constant-time behavior or physical memory erasure.

## Integrity and reuse

Run `./scripts/check_manifest.sh` in a clean Git checkout to compare the
tracked inventory and file digests with [SHA256SUMS](SHA256SUMS).
The manifest covers every tracked file except itself. For authenticity,
obtain the commit ID independently.

[MIT](LICENSES/MIT.txt) applies to first-party content here with two
whole-file exceptions. Order 2396 uses [CC BY 4.0](LICENSES/CC-BY-4.0.txt)
and order 2572 uses [Apache-2.0](LICENSES/Apache-2.0.txt).
See [LICENSE](LICENSE), [REUSE.toml](REUSE.toml) and the
[matrix credits](certificates/hadamard/#attribution). Cite the exact
revision, path, theorem and any underlying data source.
