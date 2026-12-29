# Zero-Axiom Lean 4.36.0 Proofs and ISO C99 Certificates

**Version 0.35** · [Verification workflow](.github/workflows/verify-zero-axiom.yml) · [Catalogue](CATALOGUE_MANIFEST.json) · [Checksums](SHA256SUMS) · [Licenses](LICENSE)

This collection pairs mathematical proofs with reproducible finite computations.
Each Lean source builds on the implicit `Init` prelude without explicit imports.
The axiom audit covers every declaration added by the module, including definitions
and generated auxiliaries. Assumptions in the theorem statements remain in force.

Version 0.35 connects three quantum calculations to executable integer operations.
The proofs identify a physical residual on a number sector, the phase of a sequence
of lattice interactions, and the matrix elements of a two-site hopping evolution.
Each calculation has a standalone Lean source and an ISO C99 checker.

[External contributions](#merged-external-contributions) · [Perfect Lean](#perfect-lean-architecture) · [Quantum proofs](#quantum-congruent-proofs) · [Certificates](#certificate-catalogue) · [Collections](#pure-mathematics-physics-and-reference-editions) · [Release history](#release-history) · [Reproduction](#reproducing-the-lean-and-c99-checks) · [Licensing](#integrity-attribution-and-licensing)

## Merged External Contributions

The following nine contributions had merged by **29 December 2026**.
The standings refer to the two snapshots below. Dates are in UTC.

### Analytic and combinatorial optimization

The [optimization problems tracker at `1a3125d8876d`](https://github.com/teorth/optimizationproblems/tree/1a3125d8876da613ee4c2b2b0dd29849b97f5800)
marks all four entries with an asterisk. Its [verification note](https://github.com/teorth/optimizationproblems/blob/1a3125d8876da613ee4c2b2b0dd29849b97f5800/README.md#L11-L13)
describes the minimal checks applied to such reported bounds. Positions count
every row in the corresponding lower- or upper-bound table, starting at its
strongest end. The problem numbers link to the exact rows.

| Problem | Merged PR | Reported bound | Position | Local certificate |
| --- | --- | --- | --- | --- |
| [1c](https://github.com/teorth/optimizationproblems/blob/1a3125d8876da613ee4c2b2b0dd29849b97f5800/constants/1c.md#L49) · Autocorrelation | [#1547](https://github.com/teorth/optimizationproblems/pull/1547) · 27 Dec | $C_{1c}>c$, with the [79-place rational](#problem-1c) below | **1st of 15** lower bounds | [Bernstein witness](certificates/autocorrelation/) |
| [93a](https://github.com/teorth/optimizationproblems/blob/1a3125d8876da613ee4c2b2b0dd29849b97f5800/constants/93a.md#L24) · Positive sign uncertainty | [#1560](https://github.com/teorth/optimizationproblems/pull/1560) · 27 Dec | $C_{93}\le 190519/(200000\pi)<0.30322040602924807476$ | **1st of 14** upper bounds | [Spline and real interpretation](certificates/sign-uncertainty/SPLINE.md) |
| [97a](https://github.com/teorth/optimizationproblems/blob/1a3125d8876da613ee4c2b2b0dd29849b97f5800/constants/97a.md#L44) · Reciprocal Fourier constant | [#1606](https://github.com/teorth/optimizationproblems/pull/1606) · 29 Dec | $C_{97a}\ge 50000000000000/58750877409459$ | **1st of 14** lower bounds | [Fourier bound](certificates/reciprocal-fourier/) |
| [49a](https://github.com/teorth/optimizationproblems/blob/1a3125d8876da613ee4c2b2b0dd29849b97f5800/constants/49a.md#L112) · Three-sunflower-free capacity | [#1637](https://github.com/teorth/optimizationproblems/pull/1637) · 29 Dec | $C_{49}\ge 1.5749384658$ | **3rd of 43** lower bounds | [Capacity bound](certificates/sunflower-capacity/) |

### Fault-tolerant quantum circuit synthesis

The [synthesis challenge at `fe09d2d02eea`](https://github.com/unitaryfoundation/synthesis-challenge/tree/fe09d2d02eeadee8ed3c72503cf1f67e2b62dd0e)
and the [public board](https://unitaryfoundation.github.io/synthesis-challenge/leaderboard.json)
supply the entries and resources for this snapshot (29 December 2026, 09:00 UTC). All five merged on **28 December 2026**.
For these evolution tasks, the [Leader field](https://github.com/unitaryfoundation/synthesis-challenge/blob/fe09d2d02eeadee8ed3c72503cf1f67e2b62dd0e/site/site_pages.py#L625-L634)
shows the lowest T-count among valid submissions, excluding baselines.
The earlier merge wins a tie. The zero-ancilla comparison filters that same set.
The board evaluates frontier membership and levels separately.

| Task | Merged PR and entry | T-count | T-depth | Ancillas | Standing by T-count |
| --- | --- | ---: | ---: | ---: | --- |
| Heisenberg ring, 100 qubits | [#491](https://github.com/unitaryfoundation/synthesis-challenge/pull/491) · [`ring100-parallel-singlets`](https://github.com/unitaryfoundation/synthesis-challenge/blob/fe09d2d02eeadee8ed3c72503cf1f67e2b62dd0e/submissions/ring100-parallel-singlets/submission.json) | 731,255,840 | 11,723,600 | 50 | Task leader (1 of 4) |
| Heisenberg ring, 100 qubits | [#492](https://github.com/unitaryfoundation/synthesis-challenge/pull/492) · [`ring100-paired-singlets`](https://github.com/unitaryfoundation/synthesis-challenge/blob/fe09d2d02eeadee8ed3c72503cf1f67e2b62dd0e/submissions/ring100-paired-singlets/submission.json) | 946,117,840 | 20,640,320 | 0 | Lowest at zero ancillas (1 of 3) |
| H₄ chain, 8 qubits | [#493](https://github.com/unitaryfoundation/synthesis-challenge/pull/493) · [`h4-excitation-sweeps`](https://github.com/unitaryfoundation/synthesis-challenge/blob/fe09d2d02eeadee8ed3c72503cf1f67e2b62dd0e/submissions/h4-excitation-sweeps/submission.json) | 21,844 | 2,875 | 4 | Task leader (1 of 8) |
| LiH, controlled, 8 qubits | [#494](https://github.com/unitaryfoundation/synthesis-challenge/pull/494) · [`lih-parity-echo`](https://github.com/unitaryfoundation/synthesis-challenge/blob/fe09d2d02eeadee8ed3c72503cf1f67e2b62dd0e/submissions/lih-parity-echo/submission.json) | 6,221 | 1,012 | 3 | Task leader (1 of 9) |
| Stretched N₂, 10 qubits | [#495](https://github.com/unitaryfoundation/synthesis-challenge/pull/495) · [`n2-excitation-sweeps`](https://github.com/unitaryfoundation/synthesis-challenge/blob/fe09d2d02eeadee8ed3c72503cf1f67e2b62dd0e/submissions/n2-excitation-sweeps/submission.json) | 15,791 | 4,726 | 1 | Task leader (1 of 3) |

All four tasks use an error tolerance of $10^{-3}$. For the Heisenberg ring, the
[spin-exchange certificate](certificates/spin-exchange/)
develops related identities and estimates. The circuit resources and numerical
acceptance decisions come from the challenge evaluator.

## Perfect Lean Architecture

The [verification driver](scripts/verify_zero_axiom.c) distinguishes the hypotheses
of a theorem from the axioms used in its proof. For example, an ordered-field law
can be a parameter of an axiom-free theorem. Applying that theorem to a particular
field still requires a model satisfying the law.

| Check | Scope |
| --- | --- |
| Source and elaboration | Each file is compiled separately with `lean -j1 -D Elab.async=false`. The strict checks enforce source hygiene and the configured option policy. |
| Module audit | The driver computes axiom dependencies for all constants introduced by the module. This includes generated declarations. The required set is empty. |
| Structure | For the active proofs, `--elegance` checks option placement and resource overrides, reachability from the recorded roots, and unused propositional hypotheses. |
| Kernel replay | `leanchecker --fresh` checks the compiled module. The [external replay](scripts/check_export.sh) enumerates public theorems, exports their transitive closure and checks it with `nanoda_bin` and `permitted_axioms = []`. |
| Executable checks | A [slice comparison](scripts/slice_verbatim.c) matches the designated function definitions in the C99 checkers against fresh compiler output. Separate finite tests check the implementation against independently computed results. |

The three new modules have the following counts. The public theorem counts include
generated theorems. Export counts include dependencies from `Init` and can overlap
between modules. Each module has zero constants with axiom dependencies.

| Declaration record | Named roots | Source theorems | Elaborated public theorems | Module constants | Exported declarations |
| --- | ---: | ---: | ---: | ---: | ---: |
| [Block encoding](certificates/block-encoding/receipts/originals.json) | 26 | 71 | 135 | 390 | 770 |
| [Lattice phases](certificates/lattice-cohomology/receipts/originals.json) | 11 | 28 | 29 | 62 | 536 |
| [Fermion hopping](certificates/fermion-hopping/receipts/originals.json) | 8 | 31 | 40 | 99 | 462 |

## Quantum Congruent Proofs

A congruent proof relates the mathematical action of a system to what a finite
calculation reads back. For example, a residue $0\le y<m$ recovers an integer
$x$ exactly when $x\equiv y\pmod m$ and $0\le x<m$. A law bounding the trajectory
can supply the range condition at every step.

For a quantum calculation, equality of classical labels alone leaves a phase
undetermined. Pauli multiplication illustrates why the distinction matters.
With the convention $i^c X^x Z^z$, multiplication adds the binary masks by XOR
and adds $2(z\cdot x')$ to the sum of the two phase exponents modulo four.
This gives a central extension of the binary mask space by $\mathbb Z/4\mathbb Z$.
The [spin-exchange proof](certificates/spin-exchange/) develops signed Pauli
arithmetic. The three proofs introduced here track the relevant sign, integer
exponent or Gaussian integer matrix element together with the output state.

| Criterion | Question answered by the proof |
| --- | --- |
| M1 · Mathematical law | Which algebraic identity governs the calculation, and over what types? |
| M2 · Boundary | Which hypothesis is necessary, or what obstruction does a witness give? |
| M3 · Quantification | Which inputs, lengths and intermediate steps are covered? |
| M4 · Physical action | What is preserved or computed on the chosen physical domain? |
| M5 · Word computation | Which scalar function encodes the transition? |
| M6 · Exact readout | Which word inputs are admitted, and what happens to the work register? |
| M7 · Connection | Where does the decoded computation enter the proof of the physical result? |

Each of the three modules proves its own connection in Lean. Each C99 checker
contains one unmodified scalar function emitted by `lean -c`. Lean verifies the
word equations. A separate comparison checks the emitted C text, and the C99
tests exercise the compiled functions against finite reference calculations.

### Block encoding on a number sector

The [sector calculation](certificates/block-encoding/) uses linear one-body
operators and explicit laws for their coefficients and vector action. Write
$A$ for twice the original Hamiltonian and $A'$ for its centered form. For
the input superposition $v$, assume $Nv=nv$ and $NXv=XNv$, where $X$ is the
one-body correction. These hypotheses give $A'v=Av$.

A reversible binary lookup selects a sign. Within each row the cross term
$af\oplus bg$ is computed as $(a\oplus g)(b\oplus f)\oplus ab\oplus fg$.
The two XOR changes of basis are then reversed. The word function `pulse`
interprets each of eight `UInt64` inputs by its nonzero indicator. It forms
the phase from the flipped data bit and restores the initial work **bit** $t$.
The Pauli implementation takes $t=0$. Omitting the product reversal on a
clean input leaves nonzero work precisely when both changed controls are one.

For arbitrary finite row sequences and branch sums, let $U_j$ denote the decoded
action and $T_j$ the ideal signed action. The [residual theorem](certificates/block-encoding/proof/BlockEncodingShift.lean#L944)
combines the lookup and word proofs with sector invariance to obtain

$$
Av-\sum_j p_j U_jv=A'v-\sum_j p_j T_jv .
$$

An exact fit on the right gives `sectorSignal`. Suppose a size function $s$
bounds the residual by $\delta$. Let $B\ge0$ and let $w$ be a linear functional
with $w(y)\le B\,s(y)$ for every vector $y$ and $\lvert w(T_jv)\rvert\le1$ for
each branch used. Then $\sum_j\lvert p_j\rvert\ge w(Av)-\delta B$.
The [witness theorem](certificates/block-encoding/proof/BlockEncodingShift.lean#L1038)
states the precise inequalities required of $w$.

### Lattice phases

[Edge labels](certificates/lattice-cohomology/) given by the XOR of endpoint
spins telescope along arbitrary walks. For four edge bits the two-sign formula
for the square energy holds exactly when their XOR vanishes. This equivalence
concerns integer exponents before any identification modulo a phase period.

The scalar function `plaquetteWord` accepts the 32 addresses encoding four
spins and a work bit. Every `UInt64` input at least 32 returns the same rejection
code $2^{25}$, which exceeds every valid packet. Assume an integer action on the
amplitude type satisfying $T_0(v)=v$ and $T_j(T_i(v))=T_{i+j}(v)$. With clean
initial work, the decoded rotations agree with the four-edge or seven-edge
energy of a tile. The theorem [`phaseCongruence`](certificates/lattice-cohomology/proof/LatticeCohomology.lean#L390)
extends this result to any finite sequence of squares and pairs sharing an edge.
It returns the original spins and zero work and acts on the amplitude by the
total integer energy.

### Fermion hopping

For [one fixed bond](certificates/fermion-hopping/), a basis change $W$ over
the Gaussian integers satisfies $W^\dagger W=2I$. The calculation uses signed
quarter turns in the same eigenbasis. The scalar function `hopWord` takes seven
Boolean values encoded as `UInt64` digits, giving 128 input combinations.
The returned work bit equals the input bit exactly when uncomputation is enabled
or the two occupations agree.

Starting with zero work and enabling uncomputation, [`hoppingEvolution`](certificates/fermion-hopping/proof/FermionHopping.lean#L316)
identifies every entry of $W^\dagger(\prod_j D_j)W$ with twice the corresponding
decoded transition amplitude for any finite pulse list. It proves particle
number conservation and clean work at the same time. The factor of two comes
from the normalization of $W$. The diagonal matrices $D_j$ and the supplied
parity bits are specified in the certificate.

These results concern the stated mathematical models. Numerical errors and
resource counts for a synthesized circuit require independent verification.

## Certificate Catalogue

| Result | Where to start | Scope |
| --- | --- | --- |
| [Barnard–Steinerberger autocorrelation](certificates/autocorrelation/) | [All shifts](certificates/autocorrelation/proof/BarnardSteinerbergerComplete.lean#L11946) · [Witness](certificates/autocorrelation/witness.json) · [Bernstein check](certificates/autocorrelation/verify_1c_bernstein_and_smoothing.c) | A single continuous density exceeds the 79-place threshold at every shift in $[0,1]$. Lean checks formal integrals. The [real interpretation](certificates/autocorrelation/#interpretation-over-the-reals) is given separately. |
| [Dense polynomial with a sparse square](certificates/dense-polynomial/) | [Exact construction](certificates/dense-polynomial/proof/DensePolynomial.lean#L2717) | All coefficients through degree $n=612628193639826002555000001$ are nonzero integers. The square has at most $M=24743548048837$ nonzero coefficients, with $M^2<n$. |
| [Erdős minimum overlap](certificates/erdos-overlap/) | [Every shift](certificates/erdos-overlap/proof/ErdosOverlapPure.lean#L2445) | A 768-cell example has maximum overlap below $0.3808713669$. Linear interpolation uses 1,535 interior knots and two zero boundary values. |
| [Sign uncertainty in one dimension](certificates/sign-uncertainty/) | [Spline sign inequalities](certificates/sign-uncertainty/proof/SignUncertaintySplineRecord.lean#L8133) · [Real interpretation](certificates/sign-uncertainty/SPLINE.md) · [Hermite example](certificates/sign-uncertainty/#the-hermite-certificate) | For a spline with 64 pieces on $[0,16]$, Lean proves the sign conditions in an ordered field with trigonometric laws. A separate Fourier argument gives $C_{93}\le 190519/(200000\pi)<0.3032204061$. |
| [Hadamard matrices of orders 2396 and 2572](certificates/hadamard/) | [2396](certificates/hadamard/proof/Hadamard2396.lean#L2451) · [2572](certificates/hadamard/proof/Hadamard2572.lean#L2210) | Lean checks the arrays of Robert Hanson and [Kishan](certificates/hadamard/#attribution) and proves existence and the row Gram identities over any commutative ring. Order 2676 is outside their scope. |
| [Powered descent](certificates/rocket-landing/) | [Dual bound](certificates/rocket-landing/proof/GFoldLosslessSOCP.lean#L919) · [Interval checks](certificates/rocket-landing/proof/GFoldLosslessSOCP.lean#L5004) · [Propellant bound](certificates/rocket-landing/proof/GFoldLosslessSOCP.lean#L6214) | For a 32-step model over an order-complete field, acceptance by the interval checker implies a propellant cost below 1.0001 times a positive lower bound. |
| [EPFL circuits](certificates/epfl/) | [Results and verification](certificates/epfl/README.md) · [Six proofs](certificates/epfl/proof/) | CAVLC, 42 LUT6 at depth 5. Voter, 2,964 MAJ3 at depth 25. Square, 1,752 LUT6 at depth 115. Ten separate size or depth minima in the single-output LUT6 model. The minima apply to the stated single-output problems. |
| [Degree and sensitivity](certificates/degree-sensitivity/) | [Degree bounds](certificates/degree-sensitivity/proof/DegreeSensitivity.lean) | Lower bounds on Boolean sensitivity for degrees 2 through 16 and $B_{3^k}\ge6^k$ for every natural $k$. |
| [Lieb–Oxford bounds](certificates/lieb-oxford/) | [Screening inequalities](certificates/lieb-oxford/proof/LiebOxfordConstant.lean) | A coefficient below $1.448311$ for $N\rho_0^{1/3}$ under a density cap $\rho_0$, and one below $1.632142$ for the local cloud comparison. The analytic interpretation requires separate hypotheses. |
| [Sum and product sets](certificates/sum-product/) | [Solymosi’s bound](certificates/sum-product/proof/SolymosiSumProduct.lean) | For $n\ge1$ distinct positive integers with sumset and product set sizes at most $m$, $n^4\le(1+\lfloor\log_2 n\rfloor)m^3$. |
| [Class group](certificates/class-group/) | [Three classes](certificates/class-group/proof/ClassGroupRank11Rank3.lean) | For discriminant $-34445223587$, the lattice certificates give 11-rank at least three under the ideal class interpretation. |
| [Reciprocal Fourier constant](certificates/reciprocal-fourier/) | [Both inequalities](certificates/reciprocal-fourier/proof/ReciprocalFourierBound.lean#L20343) · [C99 check](certificates/reciprocal-fourier/verify.c) | For an ordered field with trigonometric and real-line integration laws, $\mathcal C^+(4)\le 58750877409459/50000000000000$ and $C_{97a}\ge 50000000000000/58750877409459$. |
| [Three-sunflower-free capacity](certificates/sunflower-capacity/) | [Capacity bound](certificates/sunflower-capacity/proof/SunflowerCapacity.lean#L8694) · [C99 check](certificates/sunflower-capacity/verify.c) | For the maximum size $f(n)$ of a three-sunflower-free family of subsets of $[n]$, $C_{49}=\limsup_{n\to\infty} f(n)^{1/n}\ge 15749384658/10000000000=1.5749384658$. |
| [Euler factors and Monsky matrices](certificates/euler-hasse-selmer/) | [Coefficients](certificates/euler-hasse-selmer/proof/UnifiedBSDCrystal.lean#L1679) · [Hasse test](certificates/euler-hasse-selmer/proof/UnifiedBSDCrystal.lean#L2490) · [Prime case](certificates/euler-hasse-selmer/proof/UnifiedBSDCrystal.lean#L3159) | Formal Euler coefficients are multiplicative on coprime indices. The integer test decides $a^2\le 4p$. For primes $p\equiv3\pmod 8$, the single-prime Monsky matrix has trivial kernel. |
| [EPFL majority-inverter networks](certificates/epfl-mig/) | [Networks and verification](certificates/epfl-mig/README.md) · [Arithmetic proof](certificates/epfl-mig/proof/ArithmeticCircuits.lean) | Eight majority-inverter networks total 151,767 gates against 197,201 in the fixed reference profile, a reduction of 45,434 gates, checked by exhaustive C99 evaluation or LRAT refutations. |
| [Spin exchange and phase gadgets](certificates/spin-exchange/) | [Pauli and commutator bounds](certificates/spin-exchange/proof/SpinExchange.lean) · [C99 check](certificates/spin-exchange/spin_cert.c) | Signed binary Pauli multiplication, nested commutator norm bounds, reversible phase-gadget bit identities, and 100-site Heisenberg ring gate and error tallies. |
| [Block encoding](certificates/block-encoding/) | [Sector shifts and lookup](certificates/block-encoding/proof/BlockEncodingShift.lean) · [C99 check](certificates/block-encoding/c99/block_shift_cert.c) | Sector invariance, reversible signed lookup, residual transfer and a conditional dual bound. |
| [Lattice phases](certificates/lattice-cohomology/) | [Cycles and counters](certificates/lattice-cohomology/proof/LatticeCohomology.lean) · [C99 check](certificates/lattice-cohomology/c99/lattice_cohomology_cert.c) | Closed walks, four- and seven-edge energies, and exact phase composition for finite tile sequences. |
| [Fermion hopping](certificates/fermion-hopping/) | [Basis change and phases](certificates/fermion-hopping/proof/FermionHopping.lean) · [C99 check](certificates/fermion-hopping/c99/fermion_hopping_cert.c) | Two-site matrix entries over Gaussian integers for a sequence of signed quarter turns, with particle number conservation and work-bit restoration. |

The overlap and Hermite examples illustrate verification methods. Stronger bounds for those examples appear on the linked problem pages.

### Problem 1c

The exact rational from the [autocorrelation certificate](certificates/autocorrelation/) is

```text
c = 0.4103781957225154566209597054434251857438050263112890056497048678810129421334635
```

The witness has an atom at the origin
and 18 polynomial pieces of degree at most 32. With $\varepsilon=10^{-80}$,
the smoothed probability density $F$ satisfies

$$
\int_{\mathbb R} F(x)F(x+t)\,dx\ \ge\
(1-\varepsilon)(c+\varepsilon)
=c+\varepsilon(1-c-\varepsilon)>c
\qquad (0\le t\le 1).
$$

Both endpoints are included.
Run `./scripts/test_acorr.sh` to check all 71 Bernstein subintervals in C99.

## Pure Mathematics, Physics, and Reference Editions

The 125 Lean files have 123 distinct file digests. The 56 active files include
27 in `certificates/` and 29 in `pure-math/`. The 63 archived editions contain
69 Lean files across `selected/` (36), `physics/` (30) and `industrial-classic/` (3).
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

### Other proofs to read

* **Mutually unbiased bases in dimension six.** The
  [Tao S₆ proof](pure-math/proof/TaoS6MubCore.lean#L6969) excludes a
  third basis through the indicated orbit. The
  [Grassl F₆ proof](pure-math/proof/GrasslF6MubCore.lean#L7113)
  excludes a fourth basis through the Fourier matrix class. Both files
  construct examples of their ordered fields. The Grassl
  proof here does not cover the general two-parameter Fourier family.
* **Directed tori in three dimensions.** [Knuth's cycle problem](pure-math/proof/Knuth.lean#L6016)
  has a decomposition into three Hamiltonian cycles exactly for $m\ge3$
  among $m\ge2$. The [catalogue](pure-math/#finite-constructions)
  credits earlier formal proofs.
* **Renormalization.** [R65](selected/@20-lab-m20/proof/R65.lean#L22241)
  constructs a normalized fixed point, encloses a spatial scale and an
  expanding eigenvalue, and bounds a Schur quotient in the file's
  completion of a series space.
* **A short example.** [E1033](pure-math/proof/E1033.lean#L28)
  gives a 23-vertex counterexample to a triangle degree-sum threshold.

## Release History

Dates refer to commits in this repository. Each row describes material introduced or developed in that release.

| Version | Date (UTC) | Revision | Proofs and certificates |
| --- | --- | --- | --- |
| v0.35 | 2026-12-29 | `HEAD (v0.35)` | Number-sector residuals and dual bounds, closed-walk phase identities, and single-bond hopping matrices. Three C99 checkers reproduce the word transitions. |
| v0.34 | 2026-12-28 | [`820f760`](https://github.com/copull-ai/proofs/commit/820f7604769ddb1f3f60c1e9ca75aab7ca4ee3b9) | Eight EPFL majority-inverter networks with 45,434 fewer gates in total than the reference set, and spin-exchange bounds with a C99 checker. |
| v0.33 | 2026-12-28 | [`7f9fcc2`](https://github.com/copull-ai/proofs/commit/7f9fcc250ff68fd20f6278cc2e6dbc36a1bd8489) | Formal Euler factors, the integer Hasse test and the single-prime Monsky kernel calculation, with an exact C99 checker. |
| v0.32 | 2026-12-28 | [`347b374`](https://github.com/copull-ai/proofs/commit/347b374955b8a4279525ca09f8874f16c0e3dd79) | Three-sunflower-free capacity at least $1.5749384658$, with an integer C99 certificate. |
| v0.31 | 2026-12-28 | [`5765789`](https://github.com/copull-ai/proofs/commit/576578998ba19020bc11fbba1f998a4a8b4a4b6b) | The reciprocal Fourier bound at $A=4$ and a C99 verification of the finite inequalities. |
| v0.30 | 2026-12-27 | [`f99f521`](https://github.com/copull-ai/proofs/commit/f99f521b403abdc554bfe8ef61eec896c46ab5ae) | EPFL LUT6 and majority circuits, Boolean sensitivity, Lieb–Oxford screening, the sum-product bound and an imaginary quadratic class group. |
| v0.29 | 2026-12-26 | [`4cb63c8`](https://github.com/copull-ai/proofs/commit/4cb63c8b7a0ed6b3c0b7e1a31794e1e9b5851eb2) | A 64-piece spline for sign uncertainty and interval certificates for powered descent. |
| v0.28 | 2026-12-26 | [`48888a0`](https://github.com/copull-ai/proofs/commit/48888a0d209e351c619f125962f9de94eb2481d4) | The full autocorrelation argument, a dense polynomial with sparse square, minimum overlap and a Hermite sign certificate. |
| v0.27 | 2026-12-26 | [`cb61c01`](https://github.com/copull-ai/proofs/commit/cb61c01baf11ddaef98d0e00040c297018fd902e) | Hadamard matrices of orders 2396 and 2572 and an autocorrelation lower-bound witness. |
| v0.26 | 2026-12-26 | [`6841051`](https://github.com/copull-ai/proofs/commit/6841051fb583596aa56b5c671d104d9f3c039cc5) | The Grassl Fourier obstruction, concrete ordered-field models and the C99 comparison of embedded scalar functions. |
| v0.25 | 2026-12-25 | [`867b482`](https://github.com/copull-ai/proofs/commit/867b4823b4c8408e5e974158c8212d858252396e) | The Tao matrix obstruction in dimension six, the directed torus classification, the quartic query construction and C99 verification tools. |

## Reproducing the Lean and C99 Checks

### Reproduce the Lean checks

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

To replay the three proofs added in this revision, run

```sh
./scripts/recheck.sh --strict-lexical --elegance \
  certificates/block-encoding certificates/lattice-cohomology certificates/fermion-hopping
```

To check **all 27 Lean files in `certificates/`**, run

```sh
./scripts/recheck.sh
```

The default is serial. Allow several hours and 16 GiB of RAM. The stack hard limit should allow 128 MiB. For a smaller first test use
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

A full run applies external replay to the 56 files in `certificates/` and
`pure-math/`. The 63 archived editions also receive the full module axiom
audit and `leanchecker` on that run. The optional `--all` command additionally
requests external replay for these editions. Counts and measurements
retained from earlier revisions are identified in the records.

### Run the C99 checks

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
Hermite, sensitivity, screening, class group, reciprocal Fourier, Euler factor,
block encoding, lattice phase and hopping checks include scalar functions
generated by Lean. CI [checks each of these definitions](scripts/slice_verbatim.c#L164-L181)
line by line against fresh compiler output, comparing signatures and
bodies after the initial linkage macro. For the lattice calculation, use synchronous elaboration as in the
[reproduction commands](certificates/lattice-cohomology/#reproduction).
Parsers, arithmetic adapters and the other
handwritten calculations remain part of the trust assumptions for the
C checks. The sunflower verifier uses exact integer arithmetic.
Lean verification runs independently of the C outputs.

## Integrity, Attribution, and Licensing

In a clean Git checkout, run `./scripts/check_manifest.sh` to compare the
tracked inventory and file digests with [SHA256SUMS](SHA256SUMS). The
script uses Bash, GNU coreutils, `xargs -0` and `cmp`.
The manifest covers every tracked file except itself. For authenticity,
obtain the commit ID independently. The catalogue links
to selected earlier work. An empty list makes no priority claim.

[MIT](LICENSES/MIT.txt) applies to first-party material except for seven files.
The order 2396 and 2572 proofs use [CC BY 4.0](LICENSES/CC-BY-4.0.txt)
and [Apache-2.0](LICENSES/Apache-2.0.txt), respectively.
The [Euler and Selmer proof and C99 program](certificates/euler-hasse-selmer/#licensing)
carry `LicenseRef-NatsukiYamaguchi-Academic-NC-1.0 AND CC-BY-NC-4.0`.
The Lean files for block encoding, lattice phases and fermion hopping carry
`LicenseRef-NatsukiYamaguchi-Academic-NC-1.0`. Their C99 checkers use MIT.
See [LICENSE](LICENSE), [REUSE.toml](REUSE.toml) and the
[matrix credits](certificates/hadamard/#attribution). The EPFL references retain the
[upstream MIT notice](certificates/epfl/LICENSE.epfl) and [source credits](certificates/epfl/#license-and-credits). Cite the exact
revision, path, theorem and any underlying data source.

Natsuki Yamaguchi · [Copull](https://copull.ai) · [Repository](https://github.com/copull-ai/proofs)
