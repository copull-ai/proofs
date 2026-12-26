# Lean formalizations and exact certificates

**Version 0.29 · Lean 4.36.0** · [Verification workflow](.github/workflows/verify-zero-axiom.yml) · [Catalogue](CATALOGUE_MANIFEST.json) · [Licenses](LICENSE)

This collection contains standalone Lean proofs and reproducible finite
calculations. Each proof file states its own definitions and hypotheses.
The files have no explicit imports and use Lean's implicit `Init` prelude.
All module constants passed the axiom audit with no dependencies on
axioms. Hypotheses in theorem statements still apply. For the files in
`certificates/` and the [pure mathematics collection](pure-math/), CI also
replays the public theorem closures in the independent Rust kernel
`nanoda_bin`.

## Certificates

| Result | Where to start | Scope |
| --- | --- | --- |
| [Barnard–Steinerberger autocorrelation](certificates/autocorrelation/) | [All shifts](certificates/autocorrelation/proof/BarnardSteinerbergerComplete.lean#L11946) · [Witness](certificates/autocorrelation/witness.json) · [Bernstein check](certificates/autocorrelation/verify_1c_bernstein_and_smoothing.py) | The [proposed threshold](https://github.com/teorth/optimizationproblems/pull/1547) for a continuous probability density exceeds [Du's stated lower bound](https://github.com/teorth/optimizationproblems/pull/1438) by more than $2.63\times10^{-44}$. Lean checks one piecewise polynomial at every shift in a formal integral model. The [real interpretation](certificates/autocorrelation/#interpretation-over-the-reals) is given separately. |
| [Dense polynomial with a sparse square](certificates/dense-polynomial/) | [Exact construction](certificates/dense-polynomial/proof/DensePolynomial.lean#L2717) | All coefficients through degree $n=612628193639826002555000001$ are nonzero integers. The square has at most $M=24743548048837$ nonzero coefficients, with $M^2<n$. |
| [Erdős minimum overlap](certificates/erdos-overlap/) | [Every shift](certificates/erdos-overlap/proof/ErdosOverlapPure.lean#L2445) | A 768-cell example has maximum overlap below $0.3808713669$. Linear interpolation uses 1,535 interior knots and two zero boundary values. |
| [Sign uncertainty in one dimension](certificates/sign-uncertainty/) | [Spline sign inequalities](certificates/sign-uncertainty/proof/SignUncertaintySplineRecord.lean#L8133) · [Real interpretation](certificates/sign-uncertainty/SPLINE.md) · [Hermite example](certificates/sign-uncertainty/#the-hermite-certificate) | For a spline with 64 pieces on $[0,16]$, Lean proves the sign conditions in an ordered field with trigonometric laws. A separate Fourier argument gives $C_{93}\le 190519/(200000\pi)<0.3032204061$. |
| [Hadamard matrices of orders 2396 and 2572](certificates/hadamard/) | [2396](certificates/hadamard/proof/Hadamard2396.lean#L2451) · [2572](certificates/hadamard/proof/Hadamard2572.lean#L2210) | Lean checks the arrays of Robert Hanson and [Kishan](certificates/hadamard/#attribution) and proves existence and the row Gram identities over any commutative ring. Order 2676 is outside their scope. |
| [Powered descent](certificates/rocket-landing/) | [Dual bound](certificates/rocket-landing/proof/GFoldLosslessSOCP.lean#L919) · [Interval checks](certificates/rocket-landing/proof/GFoldLosslessSOCP.lean#L5004) · [Propellant bound](certificates/rocket-landing/proof/GFoldLosslessSOCP.lean#L6214) | For a 32-step model over an order-complete field, acceptance by the interval checker implies a propellant cost below 1.0001 times a positive lower bound. |

The overlap and Hermite examples illustrate verification methods. Stronger bounds for those examples appear on the linked problem pages.

The exact 79-place threshold proposed for [problem 1c](https://github.com/teorth/optimizationproblems/blob/ce3f5bfc89f32f8264a8f468eabc867f92e5a777/constants/1c.md) is

```text
0.4103781957225154566209597054434251857438050263112890056497048678810129421334635
```

These digits specify a rational witness threshold. They give no matching
upper bound. From the repository root, this Python 3.10+ command checks all
71 Bernstein subintervals using the standard library. It reads the witness
and the Lean source as data.

```sh
python3 -IB certificates/autocorrelation/verify_1c_bernstein_and_smoothing.py
```

## Other proofs to read

* **Mutually unbiased bases in dimension six.** The
  [Tao S₆ proof](pure-math/proof/TaoS6MubCore.lean#L6969) excludes a
  third basis through the indicated orbit. The
  [Grassl F₆ proof](pure-math/proof/GrasslF6MubCore.lean#L7113)
  excludes a fourth basis through the Fourier matrix class. Both files
  construct examples of their ordered fields. A [separate pull request](https://github.com/OIerYangJZ/mub6-triples-lean/pull/2)
  proves the Tao obstruction (`taoNoThird`, H3) over Mathlib's `ℂ`.
  H1 and H2 are separate requirements for the assembly. The Grassl
  proof here does not cover the general two-parameter Fourier family.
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

On x86-64 Linux, use Bash 4 or later, a C99 compiler, GNU coreutils,
standard POSIX tools and the
[official Lean 4.36.0 binary release](https://github.com/leanprover/lean4/releases/tag/v4.36.0).
With [elan](https://github.com/leanprover/elan) on the path, run
`elan toolchain install leanprover/lean4:v4.36.0` once. The checked-in
[toolchain file](lean-toolchain) selects that release. Its Linux distribution
includes `leanchecker`, `leanexport` (lean4export 3.1.0) and
[`nanoda_bin` 0.4.17](https://github.com/ammkrn/nanoda_lib/tree/4c544ed4099c8227f07d5de77ad1e69fb0740a27).
No separate Rust build or Mathlib download is required.

Run the scripts from the checkout root. They build temporary executables.
If `/tmp` disallows execution, set `TMPDIR` to an absolute path on a
writable filesystem that permits it.

To check **all 9 Lean files in `certificates/`**, run

```sh
./scripts/recheck.sh
```

The default is serial. We recommend allowing several minutes and 16 GiB
of RAM. The stack hard limit should allow 128 MiB. For a smaller first test use
`./scripts/recheck.sh physics/P01-lab-p01`. To check a different set, run

```sh
./scripts/recheck.sh --strict-lexical --elegance pure-math
./scripts/recheck.sh --all
```

The second command includes the archive and can take hours. The wrapper
supplies `--strict-lexical --elegance` when called without arguments.
With arguments, it passes your selection to the driver.
The [driver](scripts/verify_zero_axiom.c) elaborates each source with
`lean -j1 -D Elab.async=false`, then runs `leanchecker --fresh` and audits
**every module constant** for axiom dependencies, including generated
declarations. It enumerates public theorems from the compiled environment.
The [export step](scripts/check_export.sh)
checks the tool versions, exports the transitive closure of those theorems
and requires `nanoda_bin` to accept it with `permitted_axioms = []`.
The number of named entry points, the module constant count and the
number of declarations in the export measure different things.

CI applies the external replay to the 38 files in `certificates/` and
`pure-math/`. The 63 archived editions also receive the full module axiom
audit and `leanchecker` in CI. The optional `--all` command additionally
requests external replay for these editions. Counts and measurements
retained from earlier revisions are identified in the records.

## Run the C99 checks

These scripts require Bash, GNU coreutils, `cmp`, `grep`, `sed`, Python 3.10+
and a C99 compiler (`cc`) with undefined-behavior sanitizer support.
The powered-descent tests also require Linux on an ELF target, GCC with
AddressSanitizer and UndefinedBehaviorSanitizer, and GNU binutils (`ld` and `nm`).
Run the scripts from the repository root.

```sh
./scripts/test_acorr.sh
bash certificates/autocorrelation/test_complete.sh
./scripts/test_certificates.sh
./scripts/test_sign_spline.sh
./scripts/test_rocket.sh
```

The two autocorrelation programs, the dense polynomial checker, the
spline checker and the powered-descent programs are handwritten. The overlap and Hermite programs contain small
Lean-generated functions. CI [checks each definition](scripts/slice_verbatim.c#L164-L181)
line by line against fresh compiler output, comparing signatures and
bodies after the initial linkage macro. Parsers, arithmetic adapters and the other
handwritten calculations remain part of the trust assumptions for the
C checks. Lean verification runs independently of the C outputs.

## Archive and implementation examples

The repository has 107 Lean files with 105 distinct file digests. Shared
material and variants mean that these counts measure files.
The [edition guide](docs/editions.md) describes the small examples,
the supported tests and their limits.

* [Pure mathematics](pure-math/) contains 29 proofs, a topic index and
  seven C99 companions. The [handwritten scalar adapter](pure-math/c99/scalar_shim.h)
  belongs to the trusted computing base for running those companions.
* [Selected editions](selected/) and [physics](physics/) include minimal
  algebraic and structural examples alongside longer developments. A
  package's `proof/scope.json` and theorem statements specify its reach.
  The C examples illustrate individual operations. For instance, the
  [R65 example](selected/@20-lab-m20/src/kernels.c#L10-L20) computes a
  rounded integer update used in the proof.
* [Reference implementations](industrial-classic/) include handwritten
  C and Rust. The model proofs do not establish compiler-output
  equivalence, hardware constant-time behavior or physical memory erasure.

## Integrity and reuse

In a clean Git checkout, run `./scripts/check_manifest.sh` to compare the
tracked inventory and file digests with [SHA256SUMS](SHA256SUMS). The
script uses Bash, GNU coreutils, `xargs -0` and `cmp`.
The manifest covers every tracked file except itself. For authenticity,
obtain the commit ID independently. The catalogue links
to selected earlier work. An empty list makes no priority claim.

[MIT](LICENSES/MIT.txt) applies to first-party content here with two
whole-file exceptions. Order 2396 uses [CC BY 4.0](LICENSES/CC-BY-4.0.txt)
and order 2572 uses [Apache-2.0](LICENSES/Apache-2.0.txt).
See [LICENSE](LICENSE), [REUSE.toml](REUSE.toml) and the
[matrix credits](certificates/hadamard/#attribution). Cite the exact
revision, path, theorem and any underlying data source.
