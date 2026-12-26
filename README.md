# Lean formalizations and exact certificates

**Version 0.28 · Lean 4.36.0** · [Verification workflow](.github/workflows/verify-zero-axiom.yml) · [Catalogue](CATALOGUE_MANIFEST.json) · [Licenses](LICENSE)

This collection contains standalone Lean proofs and reproducible finite
calculations. Each proof file states its own definitions and hypotheses.
The files have no explicit imports and use Lean's implicit `Init` prelude.
We check all module constants for axiom dependencies. For the files in `certificates/` and the [pure mathematics collection](pure-math/), CI also
replays the public theorem closures in the independent Rust kernel
`nanoda_bin`.

## Certificates

| Result | Where to start | Scope |
| --- | --- | --- |
| [Barnard–Steinerberger autocorrelation](certificates/autocorrelation/) | [All shifts](certificates/autocorrelation/proof/BarnardSteinerbergerComplete.lean#L11946) · [Witness](certificates/autocorrelation/witness.json) · [Bernstein check](certificates/autocorrelation/verify_1c_bernstein_and_smoothing.py) | A continuous probability density improves [Du's stated lower bound](https://github.com/teorth/optimizationproblems/pull/1438) by more than $2.63\times10^{-44}$. Lean checks one piecewise polynomial at every shift in a formal integral model. The [real interpretation](certificates/autocorrelation/#interpretation-over-the-reals) is given separately. |
| [Dense polynomial with a sparse square](certificates/dense-polynomial/) | [Exact construction](certificates/dense-polynomial/proof/DensePolynomial.lean#L2717) | All coefficients through degree $n$ are nonzero integers. The square has at most $M=24743548048837$ nonzero coefficients, with $M^2<n$. |
| [Erdős minimum overlap](certificates/erdos-overlap/) | [Every shift](certificates/erdos-overlap/proof/ErdosOverlapPure.lean#L2445) | A 768-cell example has maximum overlap below $0.3808713669$. Linear interpolation reduces the calculation to 1,535 knots. |
| [Sign uncertainty in one dimension](certificates/sign-uncertainty/) | [Hermite sign proof](certificates/sign-uncertainty/proof/SignUncertaintyHermiteFull.lean#L5623) | A degree-48 polynomial has the required sign on a half-line. The accompanying Fourier argument gives an upper bound of $0.3194510401$. |
| [Hadamard matrices of orders 2396 and 2572](certificates/hadamard/) | [2396](certificates/hadamard/proof/Hadamard2396.lean#L2451) · [2572](certificates/hadamard/proof/Hadamard2572.lean#L2210) | Lean checks the arrays of Robert Hanson and K. Kumar and proves existence and the row Gram identities over any commutative ring. Order 2676 is outside their scope. |

The overlap and sign uncertainty examples illustrate verification methods.
Stronger bounds appear on the linked problem pages.

The exact 79-place lower bound for [problem 1c](https://github.com/teorth/optimizationproblems/blob/ce3f5bfc89f32f8264a8f468eabc867f92e5a777/constants/1c.md) is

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
  [Tao S₆ proof](pure-math/proof/TaoS6MubCore.lean#L6969) excludes a
  third basis through the indicated orbit. The
  [Grassl F₆ proof](pure-math/proof/GrasslF6MubCore.lean#L7113)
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

From a checkout, the command for **all seven Lean files in `certificates/`** is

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

CI applies the external replay to the 36 files in `certificates/` and
`pure-math/`. The 63 archived editions also receive the full module axiom
audit and `leanchecker` in CI. The optional `--all` command additionally
requests external replay for these editions. Counts and measurements
retained from earlier revisions are identified in the records.

## Run the C99 checks

With the same compiler, GNU coreutils, Python 3.10+ and support for
undefined-behavior sanitization, run the following from the repository root.

```sh
./scripts/test_acorr.sh
bash certificates/autocorrelation/test_complete.sh
./scripts/test_certificates.sh
```

The two autocorrelation programs and the dense polynomial checker
are handwritten. The overlap and Hermite programs contain small
Lean-generated functions. CI compares these slices byte for byte
with freshly generated C. Parsers, arithmetic adapters and the other
handwritten calculations remain part of the trust assumptions for the
C checks. Lean verification runs independently of the C outputs.

## Archive and implementation examples

The repository has 105 Lean files with 103 distinct file digests. Shared
material and variants mean that these counts measure files.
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
