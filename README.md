# Lean formalizations and exact certificates

**Version 0.34 · Lean 4.36.0** · [Verification workflow](.github/workflows/verify-zero-axiom.yml) · [Catalogue](CATALOGUE_MANIFEST.json) · [Licenses](LICENSE)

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
| [Barnard–Steinerberger autocorrelation](certificates/autocorrelation/) | [All shifts](certificates/autocorrelation/proof/BarnardSteinerbergerComplete.lean#L11946) · [Witness](certificates/autocorrelation/witness.json) · [Bernstein check](certificates/autocorrelation/verify_1c_bernstein_and_smoothing.c) | [Problem 1c](https://github.com/teorth/optimizationproblems/pull/1547), merged 27 December 2026. A single continuous density exceeds the 79-place threshold at every shift in $[0,1]$. Lean checks formal integrals. The [real interpretation](certificates/autocorrelation/#interpretation-over-the-reals) is given separately. |
| [Dense polynomial with a sparse square](certificates/dense-polynomial/) | [Exact construction](certificates/dense-polynomial/proof/DensePolynomial.lean#L2717) | All coefficients through degree $n=612628193639826002555000001$ are nonzero integers. The square has at most $M=24743548048837$ nonzero coefficients, with $M^2<n$. |
| [Erdős minimum overlap](certificates/erdos-overlap/) | [Every shift](certificates/erdos-overlap/proof/ErdosOverlapPure.lean#L2445) | A 768-cell example has maximum overlap below $0.3808713669$. Linear interpolation uses 1,535 interior knots and two zero boundary values. |
| [Sign uncertainty in one dimension](certificates/sign-uncertainty/) | [Spline sign inequalities](certificates/sign-uncertainty/proof/SignUncertaintySplineRecord.lean#L8133) · [Real interpretation](certificates/sign-uncertainty/SPLINE.md) · [Hermite example](certificates/sign-uncertainty/#the-hermite-certificate) | For a spline with 64 pieces on $[0,16]$, Lean proves the sign conditions in an ordered field with trigonometric laws. A separate Fourier argument gives $C_{93}\le 190519/(200000\pi)<0.3032204061$. |
| [Hadamard matrices of orders 2396 and 2572](certificates/hadamard/) | [2396](certificates/hadamard/proof/Hadamard2396.lean#L2451) · [2572](certificates/hadamard/proof/Hadamard2572.lean#L2210) | Lean checks the arrays of Robert Hanson and [Kishan](certificates/hadamard/#attribution) and proves existence and the row Gram identities over any commutative ring. Order 2676 is outside their scope. |
| [Powered descent](certificates/rocket-landing/) | [Dual bound](certificates/rocket-landing/proof/GFoldLosslessSOCP.lean#L919) · [Interval checks](certificates/rocket-landing/proof/GFoldLosslessSOCP.lean#L5004) · [Propellant bound](certificates/rocket-landing/proof/GFoldLosslessSOCP.lean#L6214) | For a 32-step model over an order-complete field, acceptance by the interval checker implies a propellant cost below 1.0001 times a positive lower bound. |
| [EPFL circuits](certificates/epfl/) | [Results and verification](certificates/epfl/README.md) · [Six proofs](certificates/epfl/proof/) | CAVLC, 42 LUT6 at depth 5. Voter, 2,964 MAJ3 at depth 25. Square, 1,752 LUT6 at depth 115. Ten separate size or depth minima in the single-output LUT6 model. The three candidate sizes are not claimed optimal. |
| [Degree and sensitivity](certificates/degree-sensitivity/) | [Degree bounds](certificates/degree-sensitivity/proof/DegreeSensitivity.lean) | Lower bounds on Boolean sensitivity for degrees 2 through 16 and $B_{3^k}\ge6^k$ for every natural $k$. |
| [Lieb–Oxford bounds](certificates/lieb-oxford/) | [Screening inequalities](certificates/lieb-oxford/proof/LiebOxfordConstant.lean) | A coefficient below $1.448311$ for $N\rho_0^{1/3}$ under a density cap $\rho_0$, and one below $1.632142$ for the local cloud comparison. The analytic interpretation requires separate hypotheses. |
| [Sum and product sets](certificates/sum-product/) | [Solymosi’s bound](certificates/sum-product/proof/SolymosiSumProduct.lean) | For $n\ge1$ distinct positive integers with sumset and product set sizes at most $m$, $n^4\le(1+\lfloor\log_2 n\rfloor)m^3$. |
| [Class group](certificates/class-group/) | [Three classes](certificates/class-group/proof/ClassGroupRank11Rank3.lean) | For discriminant $-34445223587$, the lattice certificates give 11-rank at least three under the ideal class interpretation. |
| [Reciprocal Fourier constant](certificates/reciprocal-fourier/) | [Both inequalities](certificates/reciprocal-fourier/proof/ReciprocalFourierBound.lean#L20343) · [C99 check](certificates/reciprocal-fourier/verify.c) | For an ordered field with trigonometric and real-line integration laws, $\mathcal C^+(4)\le 58750877409459/50000000000000$ and $C_{97a}\ge 50000000000000/58750877409459$. |
| [Three-sunflower-free capacity](certificates/sunflower-capacity/) | [Capacity bound](certificates/sunflower-capacity/proof/SunflowerCapacity.lean#L8694) · [C99 check](certificates/sunflower-capacity/verify.c) | For the maximum size $f(n)$ of a three-sunflower-free family of subsets of $[n]$, $C_{49}=\limsup_{n\to\infty} f(n)^{1/n}\ge 15749384658/10000000000=1.5749384658$. |
| [Euler factors and Monsky matrices](certificates/euler-hasse-selmer/) | [Coefficients](certificates/euler-hasse-selmer/proof/UnifiedBSDCrystal.lean#L1679) · [Hasse test](certificates/euler-hasse-selmer/proof/UnifiedBSDCrystal.lean#L2490) · [Prime case](certificates/euler-hasse-selmer/proof/UnifiedBSDCrystal.lean#L3159) | Formal Euler coefficients are multiplicative on coprime indices. The integer test decides $a^2\le 4p$. For primes $p\equiv3\pmod 8$, the single-prime Monsky matrix has trivial kernel. |
| [EPFL majority-inverter networks](certificates/epfl-mig/) | [Networks and verification](certificates/epfl-mig/README.md) · [Arithmetic proof](certificates/epfl-mig/proof/ArithmeticCircuits.lean) | Eight majority-inverter networks total 151,767 gates against 197,201 in the fixed reference profile, a reduction of 45,434 gates, checked by exhaustive C99 evaluation or LRAT refutations. |
| [Spin exchange and phase gadgets](certificates/spin-exchange/) | [Pauli and commutator bounds](certificates/spin-exchange/proof/SpinExchange.lean) · [C99 check](certificates/spin-exchange/spin_cert.c) | Signed binary Pauli multiplication, nested commutator norm bounds, reversible phase-gadget bit identities, and 100-site Heisenberg ring gate and error tallies. |

The overlap and Hermite examples illustrate verification methods. Stronger bounds for those examples appear on the linked problem pages.

### Problem 1c

Natsuki Yamaguchi (Copull) · [Yam2026-1c79](https://github.com/teorth/optimizationproblems/blob/11cf7119eac93d6ca01a5cd52a331b3bba815fd6/constants/1c.md)

```text
c = 0.4103781957225154566209597054434251857438050263112890056497048678810129421334635
```

This is an exact rational lower bound. The witness has an atom at the origin
and 18 polynomial pieces of degree at most 32. With $\varepsilon=10^{-80}$,
the smoothed probability density $F$ satisfies

$$
\int_{\mathbb R} F(x)F(x+t)\,dx\ \ge\
(1-\varepsilon)(c+\varepsilon)
=c+\varepsilon(1-c-\varepsilon)>c
\qquad (0\le t\le 1).
$$

Both endpoints are included. Optimality remains open.
Run `./scripts/test_acorr.sh` to check all 71 Bernstein subintervals in C99.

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

To check **all 24 Lean files in `certificates/`**, run

```sh
./scripts/recheck.sh
```

The default is serial. We recommend allowing several hours and 16 GiB
of RAM. The stack hard limit should allow 128 MiB. For a smaller first test use
`./scripts/recheck.sh physics/P01-lab-p01`. To check a different set, run

```sh
./scripts/recheck.sh --strict-lexical --elegance pure-math
./scripts/recheck.sh --all
```

The second command includes the archive and can take hours. The wrapper
supplies `--strict-lexical --elegance` when called without arguments or
with just `--jobs N`. The latter budgets 16 GiB of available memory per
concurrent certificate replay and defaults to one if the estimate is
unavailable. With explicit paths, it passes your selection to the driver.
The [driver](scripts/verify_zero_axiom.c) elaborates each source with
`lean -j1 -D Elab.async=false`, then runs `leanchecker --fresh` and audits
**every module constant** for axiom dependencies, including generated
declarations. It enumerates public theorems from the compiled environment.
The [export step](scripts/check_export.sh)
checks the tool versions, exports the transitive closure of those theorems
and requires `nanoda_bin` to accept it with `permitted_axioms = []`.
The number of named entry points, the module constant count and the
number of declarations in the export measure different things.

CI checks the complete file inventory and digests on every run. Pushes and
pull requests normally replay the changed proofs, the affected C99 checks
and their embedded Lean functions. A manual run requests the full replay,
as do a missing base revision or a change to the toolchain or shared
verification code. The [selection rules](.github/workflows/verify-zero-axiom.yml)
identify four exceptions by digest for this update. The incremental
checks use `jq` for the pure mathematics index and multi-file editions.

A full run applies external replay to the 53 files in `certificates/` and
`pure-math/`. The 63 archived editions also receive the full module axiom
audit and `leanchecker` on that run. The optional `--all` command additionally
requests external replay for these editions. Counts and measurements
retained from earlier revisions are identified in the records.

## Run the C99 checks

These scripts require Bash, GNU coreutils, `cmp`, `grep`, `sed`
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
./scripts/test_bounds.sh
sh certificates/epfl/verify.sh
sh certificates/epfl/verify.sh --ubsan
sh certificates/epfl-mig/replay.sh short
```

The [extended circuit checks](certificates/epfl/#independent-checks) also require Berkeley ABC.
The three autocorrelation programs, the dense polynomial checker, the
spline checker and the powered-descent programs are handwritten. The overlap,
Hermite, sensitivity, screening, class group, reciprocal Fourier and
Euler factor programs include small Lean-generated functions. CI [checks each of these definitions](scripts/slice_verbatim.c#L164-L181)
line by line against fresh compiler output, comparing signatures and
bodies after the initial linkage macro. Parsers, arithmetic adapters and the other
handwritten calculations remain part of the trust assumptions for the
C checks. The sunflower verifier uses exact integer arithmetic.
Lean verification runs independently of the C outputs.

## Archive and implementation examples

The repository has 122 Lean files with 120 distinct file digests. Shared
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

[MIT](LICENSES/MIT.txt) applies to first-party material except for four files.
The order 2396 and 2572 proofs use [CC BY 4.0](LICENSES/CC-BY-4.0.txt)
and [Apache-2.0](LICENSES/Apache-2.0.txt), respectively.
The [Euler and Selmer proof and C99 program](certificates/euler-hasse-selmer/#licensing)
carry `LicenseRef-NatsukiYamaguchi-Academic-NC-1.0 AND CC-BY-NC-4.0`.
See [LICENSE](LICENSE), [REUSE.toml](REUSE.toml) and the
[matrix credits](certificates/hadamard/#attribution). The EPFL references retain the
[upstream MIT notice](certificates/epfl/LICENSE.epfl) and [source credits](certificates/epfl/#license-and-credits). Cite the exact
revision, path, theorem and any underlying data source.
