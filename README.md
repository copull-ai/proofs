# Lean 4.36.0 proofs with empty axiom ledgers and exact C99 certificates

**Version 0.43 · 2027-01-01** · [Catalogue](CATALOGUE_MANIFEST.json) · [Contributions](CONTRIBUTIONS.json) · [Verification workflow](.github/workflows/verify-zero-axiom.yml) · [Licenses](LICENSE)

This release adds [three certificates](#new-in-043) (three zero-axiom Lean 4.36.0
files, thirty-six freestanding scalar C99 word functions and eight companion ISO
C99 verification programs) covering capacity-constrained endpoint mass retention
and two-endpoint association bounds for logical-class syndrome decoding,
distinguished-site parity accounting for the conditional $18k \le n$ planar
weight-four CSS rate bound, and two-arrival tagged-cycle obstructions for
single-layer weight-four two-strip stabilizer codes through `[[332,2,21]]` and
`[[398,2,23]]`. The
[external contributions](#merged-external-contributions) include quantum LDPC
bounds, 53 merged stabilizer code and fault-tolerant memory entries, two merged
real-time and ten-times decoder entries and 37 merged circuit synthesis entries.

Every Lean file states its own definitions and assumptions. The proofs
use Lean's implicit `Init` prelude with no explicit imports. The module
audit checks every constant, including generated declarations, for
dependencies on axioms. The statement of each theorem determines what
must still be supplied in an application.

For a short first check, reproduce both finite lookup minima with a C99
compiler. No proof toolchain, simulator or external dataset is needed.

```sh
d=$(mktemp -d)
cc -std=c99 -O2 -Wall -Wextra -Werror -pedantic-errors \
  certificates/heavyweight-quantum/c99/heavyweight_quantum_cert.c -o "$d/lookup"
"$d/lookup"
```

The two lines report minimum prices **498,976** and **594,976** under
a width limit of 20,000. The [Lean proof](certificates/heavyweight-quantum/proof/HeavyweightQuantumBounds.lean#L955)
bounds every allowed layout. The [C99 replay](certificates/heavyweight-quantum/)
enumerates all 45,912 layouts and checks the running minimum after each offer.

## New in 0.43

* [Retained mass under endpoint capacity constraints for logical-class decoding](certificates/decoder-endpoint-capacity/)
  proves exact linear-to-hyperbolic contact inequalities (`EndpointCapacity.line_iff`,
  `curve_iff`), positive-association two-endpoint bounds (`simultaneous`) and a
  four-word screening kernel (`DecoderEndpointCapacity.lean`,
  `decoder_endpoint_capacity_cert.c`).
* [Distinguished-site parity accounting and planar weight-four CSS rate bounds](certificates/qldpc-parity/)
  certifies distinguished-site event accounting, prefix reserve invariants and
  the conditional $18k \le n$ planar weight-four CSS rate inequality
  (`Parity.lean`, `parity_cert.c`, `parity_groups.c`, `parity_grid.c`).
* [Two-arrival tagged-cycle obstructions and two-strip planar weight-four stabilizer codes](certificates/qldpc-strip-routes/)
  proves two-arrival tagged suffix bounds, union-billing site costs and
  conditional code presentations through `[[332,2,21]]` and `[[398,2,23]]`
  (`Routes.lean`, `routes_cert.c`, `crossings.c`, `span.c`, `strip_structure.c`).

Run `./scripts/test_v043_certificates.sh` to execute all C99 certifiers,
endpoint limit checks, parity prefix sweeps and tagged-route controls under
standard and UndefinedBehaviorSanitizer builds.

## Earlier in 0.42

* [Chebyshev-Fisher query efficiency and Ziv-Zakai lower bounds for quantum amplitude estimation](certificates/qae-chebyshev-fisher-lower-bound/)
  proves cleared Bernoulli Fisher identities, adaptive finite-tree Cramér-Rao
  accumulations, coprime odd-degree squared-cosine reflection identifiability
  criteria, valley-filled Ziv-Zakai tail floors and an exact base-65536
  accounting stamp kernel across the four depth caps 125, 260, 540 and 1,000
  (`QaeChebyshevFisherLowerBound.lean`, `qae_chebyshev_fisher_cert.c`,
  `finite_checks.c`, `stamp_tests.c`).

Run `./scripts/test_v042_certificates.sh` to execute the C99 certifiers,
uniform-prior risk checks, finite identifiability sweeps and malformed-input
rejection controls under standard and UndefinedBehaviorSanitizer builds.

## Earlier in 0.41

* [Reflections, constant terms and local factors of the discriminant](certificates/gln-ramanujan-selberg-witnesses/)
  certifies determinant-sheet reflections, Capelli and Laplacian parity
  invariance, rank-two unipotent constant-term obstructions and exact
  Ramanujan $\Delta$ bounds (`RamanujanSelbergWitnesses.lean`,
  `ramanujan_selberg_cert.c`).
* [Cyclic generator masks and simultaneous residue clearance](certificates/gln-hecke-landau-radical/)
  proves radical quotient character criteria for cyclic Frobenius generators,
  subgroup image averages and single-abscissa residue vanishing under strictly
  positive Mellin weights (`HeckeLandauRadical.lean`, `hecke_landau_cert.c`).
* [Dimension-independent fourth-moment floor at stabilizer rank three](certificates/stabilizer-renyi-rank3-floor/)
  proves $\Psi_2(f) \ge 1/180$ across all qubit counts for unit vectors of
  stabilizer rank at most three (`RenyiFloor.lean`, `renyi_floor_cert.c`).
* [Short complex Barnes-Wall shells and Walsh energy](certificates/stabilizer-short-shells/)
  proves short-vector decompositions on complex Barnes-Wall lattices and
  stabilizer extent floors on tensor powers (`WalshShells.lean`,
  `walsh_shells_cert.c`).
* [Second stabilizer Renyi moment bound for four stabilizer lines](certificates/stabilizer-four-lines/)
  proves $\Psi_2(f) > 1/1024$ across all qubit counts at stabilizer rank at
  most four (`FourLines.lean`, `four_lines_cert.c`).
* [Translated Pauli support and T-gate bounds for configuration inverses](certificates/stabilizer-inverse-cost/)
  bounds inverse Pauli coefficients and proves the $945P/256$ $T$-gate floor
  for configuration degenerations (`InverseCost.lean`, `inverse_cost_cert.c`,
  `stream_cert.c`).
* [Syndrome coset likelihood aggregation and real-time decision bounds](certificates/qldpc-coset-realtime-decoder/)
  certifies syndrome fiber equivalences, single-fault recovery criteria,
  two-path coset likelihood reversals, Bayes risk floors and a 64-bit packed
  vote kernel (`QldpcCosetRealtimeDecoder.lean`,
  `qldpc_coset_realtime_decoder_cert.c`, `readout_bound.c`, `syndrome_census.c`).
* [Exact-arithmetic lower bounds for multi-copy magic-state stabilizer rank](certificates/magic-state-stabilizer-rank/)
  proves positive-pivot Gram exclusions, Weyl postselection recurrences and
  multi-copy stabilizer-rank lower bounds (`MagicStateStabilizerRank.lean`,
  `magic_state_stabilizer_rank_cert.c`).

Run `./scripts/test_v041_certificates.sh` to execute all eight C99 checkers
and companion scalar tests under standard and UndefinedBehaviorSanitizer builds.

## Earlier in 0.40

* [Tilted toric weight-four CSS codes and two-strip stabilizer packets](certificates/qldpc-tilted-torus/)
  certifies twelve single-layer weight-four tilted toric CSS instances
  (`82-2-9-b` through `962-2-31`, `[[d^2+1, 2, d]]` for odd $d \in \{9,\dots,31\}$),
  winding thresholds and seventeen compiled word functions (`Tilted.lean`,
  `tilted_torus_cert.c`), together with standalone planar structure checkers
  (`strip_structure.c`, `distinct.c`, `images.c`) for two-strip single-layer
  stabilizer placements (`218-2-17` and `272-2-19`).
* [Rectangular ribbon obstructions and diagonal covers](certificates/qldpc-folded-ribbon/)
  proves panel-sharing obstructions and saturating acceptance bounds on
  rectangular stabilizer ribbons (`Ribbon.lean`, `ribbon_scalar.c`), paired
  with `diagonal_cover_cert.c` across side lengths $2 \le a \le 40$.
* [Folded two-layer stabilizer plate records](certificates/qldpc-bilayer-plates/)
  certifies logical operator pairs, one-site exclusions, symplectic sheet
  criteria, rational coordinates and reversible readout pulses for
  `[[195,40,14]]`, `[[234,27,14]]` and `[[300,50,16]]` (`Plates.lean`,
  `plates_bilayer_cert.c`, `plates_bilayer_generate.c`).
* [Pair-partition and reflected cyclic weight-eight presentations](certificates/qldpc-paired-presentations/)
  certifies row weight eight, sector-exchange involutions, logical witnesses
  and erased-sector kernel separation at lengths 144, 306, 378 and 624
  (`PairedPresentations.lean`, `paired_gaps_cert.c`, `period_wide_cert.c`).

Run `./scripts/test_v040_certificates.sh` to execute all new C99 checkers
and companion scalar tests under standard and UndefinedBehaviorSanitizer builds.

## Earlier in 0.39

* [Stabilizer tradeoff and planar bounds](certificates/qldpc-bounds/)
  proves planar spatial tradeoffs, weight-four structural bounds and
  quaternary dual identities, paired with `qldpc_bounds_cert.c`.
* [Single-layer weight-four square-cover codes](certificates/qldpc-square-cover/)
  certifies sixteen connected non-CSS weight-four codes (`38-2-7` through
  `384-6-13`, including `170-2-15` and `368-8-11`) with local three-axis
  CSS obstructions.
* [Two-layer folded planar stabilizer codes](certificates/qldpc-bilayer/)
  certifies sixteen weight-six and weight-eight bilayer codes (`200-25-11`
  through `802-80-16`) with pure C99 orbit expansion and quaternary dual checks.
* [Unrestricted cyclic weight-eight CSS codes](certificates/qldpc-unrestricted/)
  certifies cyclic seed tables, orthogonality and distance bounds at lengths
  300, 324, 520 and 576 (`Code300.lean`, `Code324.lean`, `Code520.lean`,
  `Code576.lean` and `css_cert.c`).
* [Fault-tolerant syndrome schedules and worksheets](certificates/ftqc-fullstack-system/)
  proves conflict-free parallel gate scheduling, flag-hook bounds and
  exact rational resource accounting (`ftqc_fullstack_cert.c`).
* [Heighted place-mark thresholds](certificates/heighted-place-marks/)
  proves exclusion for one or two neutral marks and reduces three pairwise
  complementary half-rank marks to the single breakpoint $u_* = 3d/2$
  (`2H < 3dR`), with an exhaustive C99 finite-section checker.
* [Thirty-theorem RH dependency spine and Mellin residue clearance](certificates/gln-rh-spine/)
  pairs an MIT-licensed ISO C99 Steiner-arborescence extractor and 8-query
  root-separation verifier (`ndjson_spine_extractor.c`, [`RH30.md`](certificates/gln-rh-spine/RH30.md))
  with a conditional zero-axiom Mellin residue clearance core (`MellinResidueClearanceCore.lean`).

Run `./scripts/test_v039_certificates.sh` to execute all seven C99 checkers
and companion tests under standard and UndefinedBehaviorSanitizer builds.

## Earlier in 0.38

### Quantum circuits and resource bounds

* [Spectral bounds and lookup costs](certificates/heavyweight-quantum/)
  gives energy inequalities, conserved terms, local phases and the two
  finite minima above.
* [Kagome and NMR networks](certificates/kagome-nmr/) gives a four-colour
  partition for 81 bonds, rules out three colours for that conflict graph
  and obtains layer minima of three and two in the specified NMR model.
  The lower bound of 125,553,848 work units requires the stated traversal
  and pricing assumptions.

Run `./scripts/test_quantum.sh` for all nine circuit and resource
certificates, including the two [OpenQASM exporters](#quantum-series).

### Square levels and character streams

[Square levels, integral lattices and character streams](certificates/langlands-ramanujan/)
explains how a nonzero principal eigenfunction gives a character component
at square level. The [comparison hypotheses](certificates/langlands-ramanujan/proof/LanglandsRamanujanShtukaBridge.lean#L1127)
state the analytic input needed to transfer a bound. A five-cycle
distinguishes integral lattices with matching rational operator data.
Two generated functions check a packed cell and a running product of units.

### Finite Gaussian matrices

[Gaussian moments and bounded energy](certificates/gaussian-positivity/)
links a Hermite factorization to exact zero tests, including a finite
Taylor expansion on separated nodes. The generated update returns
the accumulated energy exactly up to $2^{32}$, which also denotes every
larger value. Run `./scripts/test_gaussian.sh` to compare the update with
a separate integer computation and exercise its boundary cases.

### Slicing a proof export

The [export slicer](certificates/ndjson-slicer/) performs two operations
with different proof obligations.

* **Projection.** Close the requested declarations under prerequisites,
  including owners, mutual families and any implicit constants read by
  the checker. Renumber retained name, level
  and expression rows in order within each table. Names and levels have
  an implicit zero. Expression 0 is a real row. Under a complete dependency
  account, context strengthening preserves the retained judgments.
* **Theorem cuts.** A typed import needs a checked earlier proof of
  the same proposition over matching declarations. Proof irrelevance
  preserves conversion. It cannot supply the witness or establish its
  axiom dependencies. Keep computational declarations and opaque values
  intact. The [pinned checker](https://github.com/leanprover/con-ron/blob/45af676e734c2abdf6d3178f86bdf945b701b963/crates/con-ron-core/src/arena/decl_check.rs#L3059-L3152)
  checks a theorem witness before installing just its statement. Lean's
  [own kernel](https://github.com/leanprover/lean4/blob/v4.37.1/src/kernel/declaration.h#L447-L449)
  can consult theorem values.

The [soundness conditions](certificates/ndjson-slicer/README.md#two-operations-on-an-export)
and [verification guide](docs/SUTHERLAND_CON_RON_VERIFICATION_GUIDE.md)
distinguish graph checks from type checking. The C99 and Rust programs
exchange binary plans. The C99 reader can also use a frame index and
check slices against the original stream. The unmodified external
checkers decide the reported judgments. The slicer is provided **AS IS**
under the [MIT license](LICENSES/MIT.txt) with no warranty about the
intended meaning of the definitions.

Read the [99.74 GB diagnosis](docs/SUTHERLAND_CON_RON_VERIFICATION_GUIDE.md#why-the-large-cones-need-a-different-check)
alongside the [observations](docs/OBSERVATIONS.json). The 29 main
challenge cones omit [19 requested names](certificates/ndjson-slicer/requests/extra19.ids).
The external checker accepted both the eight-lane comparison and the
separate comparison for the remaining requests. Together these two runs
account for 133 and zero justified positions, respectively. The
[run record](certificates/ndjson-slicer/receipts/whole-export.json)
separates those comparisons, six individual checks and the whole export. On the
solution side, the common dependencies of ranks 7–29 alone exceed
the pinned checker's application table by at least 59,608,599 slots.

**Result for the two fixed exports.** The unmodified `con-ron` 4.37.1
checker in verified mode accepted the component checks. Together they
cover all 2,314,919 declaration groups in the solution and all 3,858
requested theorems, including 516 direct holes. Earlier proofs discharge
all 111,715 temporary theorem statements at the cut. The final answers
use no axiom in place of a requested theorem.

The [check ledger](certificates/ndjson-slicer/receipts/whole-export.json)
records 60 producer checks, 59 local comparisons, one challenge context
comparison and six final comparisons. A separate run accepted the first
850,000,000 solution lines. These 127 proof checks exclude three
diagnostics. No single run on the unsplit pair is claimed.

[`ConeReplay.discharge_theorem_cuts`](certificates/ndjson-slicer/proof/ExportConeSlicerCore.lean#L210)
explains the induction over earlier providers. Applying it requires
matching statements, complete dependency records and a valid local
checking rule. The data translation and the external checker remain
trusted. The solution uses `propext`, `Quot.sound` and `Classical.choice`.
The challenge also contains `sorryAx`. The result concerns the two
exports and leaves source elaboration and the intended mathematics
for separate review.

## Merged External Contributions

The two projects below incorporated work by Natsuki Yamaguchi.
The optimization tables use the **30 December 2026** snapshot.
The circuit comparisons use the **31 December 2026** snapshot.
All dates are UTC.

### Analytic and combinatorial optimization

Terence Tao's [`teorth/optimizationproblems`](https://github.com/teorth/optimizationproblems)
records four bounds from this collection. The
[tracker at `def279dae66a`](https://github.com/teorth/optimizationproblems/tree/def279dae66ae440cf84641ac6a6591d9aac781c)
marks each entry with an asterisk for its
[minimum level of verification](https://github.com/teorth/optimizationproblems/blob/def279dae66ae440cf84641ac6a6591d9aac781c/README.md#L11-L13).
Positions count rows from the strongest end of the relevant upper- or
lower-bound table. Each problem number links to the cited row.

| Problem | Merged in | Reported bound | Position | Certificate |
| --- | --- | --- | --- | --- |
| [1c](https://github.com/teorth/optimizationproblems/blob/def279dae66ae440cf84641ac6a6591d9aac781c/constants/1c.md#L49) · Autocorrelation | [#1547](https://github.com/teorth/optimizationproblems/pull/1547) · 27 Dec | $C_{1c}>c$, with the [79-place rational](#problem-1c) below | **1st of 15** lower bounds | [Bernstein witness](certificates/autocorrelation/) |
| [93a](https://github.com/teorth/optimizationproblems/blob/def279dae66ae440cf84641ac6a6591d9aac781c/constants/93a.md#L24) · Positive sign uncertainty | [#1560](https://github.com/teorth/optimizationproblems/pull/1560) · 27 Dec | $C_{93}\le 190519/(200000\pi)<0.30322040602924807476$ | **1st of 14** upper bounds | [Spline and real interpretation](certificates/sign-uncertainty/SPLINE.md) |
| [97a](https://github.com/teorth/optimizationproblems/blob/def279dae66ae440cf84641ac6a6591d9aac781c/constants/97a.md#L44) · Reciprocal Fourier constant | [#1606](https://github.com/teorth/optimizationproblems/pull/1606) · 29 Dec | $C_{97a}\ge 50000000000000/58750877409459$ | **1st of 14** lower bounds | [Fourier bound](certificates/reciprocal-fourier/) |
| [49a](https://github.com/teorth/optimizationproblems/blob/def279dae66ae440cf84641ac6a6591d9aac781c/constants/49a.md#L115) · Three-sunflower-free capacity | [#1674](https://github.com/teorth/optimizationproblems/pull/1674) · 30 Dec | $C_{49}>15861010844/10000000000=1.5861010844$ | **1st of 44** lower bounds | [Capacity theorem](certificates/sunflower-capacity/) |

The [49a table](https://github.com/teorth/optimizationproblems/blob/def279dae66ae440cf84641ac6a6591d9aac781c/constants/49a.md#L72-L115)
contains 44 lower bounds. Its last row, `Yam2026b-49a`, records the
strict inequality. This improves the [earlier entry](https://github.com/teorth/optimizationproblems/pull/1637#issuecomment-8175385784)
at 1.5749384658. The ranks describe the published table. Each proof and
its interpretation still require independent review.

### Fault-tolerant quantum circuit synthesis

As of **31 December 2026 UTC**, Natsuki Yamaguchi (`CYBELYSIA`) had
**33 merged entries on 17 tasks** in Unitary Foundation’s open
[Synthesis Challenge](https://unitaryfoundation.github.io/synthesis-challenge/).
Anyone can inspect the tasks in the [repository](https://github.com/unitaryfoundation/synthesis-challenge)
and follow the [submission instructions](https://github.com/unitaryfoundation/synthesis-challenge/blob/b45af82ba23a3aa023cbd30c553638cf08e2e977/SUBMIT.md).
These comparisons use [revision `b45af82ba23a`](https://github.com/unitaryfoundation/synthesis-challenge/tree/b45af82ba23a3aa023cbd30c553638cf08e2e977)
and [suite 0.18.0](https://github.com/unitaryfoundation/synthesis-challenge/blob/b45af82ba23a3aa023cbd30c553638cf08e2e977/suite/suite.json).

Each cell shows **official baseline → merged entry (reduction)**.
For each task, we use the baseline with the lowest first
[ranked cost](https://github.com/unitaryfoundation/synthesis-challenge/blob/b45af82ba23a3aa023cbd30c553638cf08e2e977/verify/frontier.py#L60-L68).
Ties use the next two costs in order, then the entry ID. The links in
a row point to pinned `submission.json` descriptors or to the merge.
The descriptors identify the circuit artifacts. The
[official verifier](https://github.com/unitaryfoundation/synthesis-challenge/tree/b45af82ba23a3aa023cbd30c553638cf08e2e977/verify)
computes the costs from those artifacts. Each comparison uses
the same task file for both circuits. Some baselines name the
earlier suite version in which the task first appeared.

For baseline $b$ and merged cost $m$, the reduction is $100(b-m)/b$.
A negative value means an increase. A dash means the baseline was zero.
Percentages are rounded to two decimal places. The
[complete comparison](docs/unitary-baselines.md) covers all **97 pairs**
with the 50 matching baselines. Its [data file](docs/unitary-comparisons.json)
gives the input digests and exact fractions for every defined percentage.

#### Reversible arithmetic

A 12-bit modular multiplier drops from 228 AND gates to 44 in [#610](https://github.com/unitaryfoundation/synthesis-challenge/pull/610). The depth drops from 228 to 17.

| Task and entry | Official reference | AND count | AND depth | Ancillas |
| --- | --- | ---: | ---: | ---: |
| [12-bit modular multiplication](https://github.com/unitaryfoundation/synthesis-challenge/blob/b45af82ba23a3aa023cbd30c553638cf08e2e977/submissions/mod-mul-12b-mersenne-folding/submission.json) · [#593](https://github.com/unitaryfoundation/synthesis-challenge/pull/593) · 30 Dec | [win4](https://github.com/unitaryfoundation/synthesis-challenge/blob/b45af82ba23a3aa023cbd30c553638cf08e2e977/submissions/baseline-arith-mod-mul-12b-win4/submission.json) | 228 → 58 (74.56%) | 228 → 19 (91.67%) | 40 → 24 (40.00%) |
| [12-bit modular multiplication](https://github.com/unitaryfoundation/synthesis-challenge/blob/b45af82ba23a3aa023cbd30c553638cf08e2e977/submissions/mod-mul-12b-suffix-prediction/submission.json) · [#610](https://github.com/unitaryfoundation/synthesis-challenge/pull/610) · 30 Dec | [win4](https://github.com/unitaryfoundation/synthesis-challenge/blob/b45af82ba23a3aa023cbd30c553638cf08e2e977/submissions/baseline-arith-mod-mul-12b-win4/submission.json) | 228 → 44 (80.70%) | 228 → 17 (92.54%) | 40 → 17 (57.50%) |
| [10-bit inverse square root](https://github.com/unitaryfoundation/synthesis-challenge/blob/b45af82ba23a3aa023cbd30c553638cf08e2e977/submissions/rsqrt-10b-signed-rows/submission.json) · [#589](https://github.com/unitaryfoundation/synthesis-challenge/pull/589) · 30 Dec | [ahammad-shift-searched](https://github.com/unitaryfoundation/synthesis-challenge/blob/b45af82ba23a3aa023cbd30c553638cf08e2e977/submissions/baseline-arith-rsqrt-10b-ahammad-shift-searched/submission.json) | 84 → 52 (38.10%) | 23 → 13 (43.48%) | 106 → 43 (59.43%) |
| [10-bit inverse square root](https://github.com/unitaryfoundation/synthesis-challenge/blob/b45af82ba23a3aa023cbd30c553638cf08e2e977/submissions/rsqrt-10b-pivot-lifetime/submission.json) · [#611](https://github.com/unitaryfoundation/synthesis-challenge/pull/611) · 30 Dec | [ahammad-shift-searched](https://github.com/unitaryfoundation/synthesis-challenge/blob/b45af82ba23a3aa023cbd30c553638cf08e2e977/submissions/baseline-arith-rsqrt-10b-ahammad-shift-searched/submission.json) | 84 → 43 (48.81%) | 23 → 12 (47.83%) | 106 → 18 (83.02%) |
| [16-bit inverse square root](https://github.com/unitaryfoundation/synthesis-challenge/blob/b45af82ba23a3aa023cbd30c553638cf08e2e977/submissions/rsqrt-16b-signed-rows/submission.json) · [#590](https://github.com/unitaryfoundation/synthesis-challenge/pull/590) · 30 Dec | [ahammad-mult](https://github.com/unitaryfoundation/synthesis-challenge/blob/b45af82ba23a3aa023cbd30c553638cf08e2e977/submissions/baseline-arith-rsqrt-16b-ahammad-mult/submission.json) | 252 → 180 (28.57%) | 31 → 20 (35.48%) | 312 → 167 (46.47%) |
| [16-bit inverse square root](https://github.com/unitaryfoundation/synthesis-challenge/blob/b45af82ba23a3aa023cbd30c553638cf08e2e977/submissions/rsqrt-16b-paired-curvature/submission.json) · [#612](https://github.com/unitaryfoundation/synthesis-challenge/pull/612) · 30 Dec | [ahammad-mult](https://github.com/unitaryfoundation/synthesis-challenge/blob/b45af82ba23a3aa023cbd30c553638cf08e2e977/submissions/baseline-arith-rsqrt-16b-ahammad-mult/submission.json) | 252 → 139 (44.84%) | 31 → 13 (58.06%) | 312 → 103 (66.99%) |
| [16-bit arcsine](https://github.com/unitaryfoundation/synthesis-challenge/blob/b45af82ba23a3aa023cbd30c553638cf08e2e977/submissions/arcsin-16b-signed-rows/submission.json) · [#592](https://github.com/unitaryfoundation/synthesis-challenge/pull/592) · 30 Dec | [ahammad-shift-searched-1](https://github.com/unitaryfoundation/synthesis-challenge/blob/b45af82ba23a3aa023cbd30c553638cf08e2e977/submissions/baseline-arith-arcsin-16b-ahammad-shift-searched-1/submission.json) | 409 → 232 (43.28%) | 44 → 23 (47.73%) | 495 → 197 (60.20%) |
| [16-bit arcsine](https://github.com/unitaryfoundation/synthesis-challenge/blob/b45af82ba23a3aa023cbd30c553638cf08e2e977/submissions/arcsin-16b-parallel-sums/submission.json) · [#613](https://github.com/unitaryfoundation/synthesis-challenge/pull/613) · 30 Dec | [ahammad-shift-searched-1](https://github.com/unitaryfoundation/synthesis-challenge/blob/b45af82ba23a3aa023cbd30c553638cf08e2e977/submissions/baseline-arith-arcsin-16b-ahammad-shift-searched-1/submission.json) | 409 → 204 (50.12%) | 44 → 15 (65.91%) | 495 → 172 (65.25%) |

#### Block encodings

The first column of costs multiplies the normalization α by the T gates per use. The final column gives the unweighted count. Both hydrogen chains have a tolerance of 0.01 hartree.

The four 108-qubit FeMoCo entries cover two error budgets for the Reiher active space. At [0.01 hartree](https://github.com/unitaryfoundation/synthesis-challenge/blob/b45af82ba23a3aa023cbd30c553638cf08e2e977/suite/tasks/block-encoding.femoco-reiher-108q-delta1e-2.json), [#616](https://github.com/unitaryfoundation/synthesis-challenge/pull/616) reduced α × T/use by 89.48% and used 5,390 more logical qubits than the baseline. At [0.0008 hartree](https://github.com/unitaryfoundation/synthesis-challenge/blob/b45af82ba23a3aa023cbd30c553638cf08e2e977/suite/tasks/block-encoding.femoco-reiher-108q-delta8e-4.json), [#617](https://github.com/unitaryfoundation/synthesis-challenge/pull/617) reduced that cost by 89.71% and used 4,914 more logical qubits. The [lookup bounds](certificates/heavyweight-quantum/) give minima of 498,976 and 594,976 in two fixed menus. These match the T gates per use in [#582](https://github.com/unitaryfoundation/synthesis-challenge/pull/582) and [#583](https://github.com/unitaryfoundation/synthesis-challenge/pull/583), respectively.

| Task and entry | Official reference | α × T/use | T-depth | Logical qubits | T/use |
| --- | --- | ---: | ---: | ---: | ---: |
| [H₄ chain, 8 qubits](https://github.com/unitaryfoundation/synthesis-challenge/blob/b45af82ba23a3aa023cbd30c553638cf08e2e977/submissions/h4-chain-pauli-orbits/submission.json) · [#551](https://github.com/unitaryfoundation/synthesis-challenge/pull/551) · 29 Dec | [df-reflected](https://github.com/unitaryfoundation/synthesis-challenge/blob/b45af82ba23a3aa023cbd30c553638cf08e2e977/submissions/baseline-be-h4-chain-8q-df-reflected/submission.json) | 36,649.64 → 1,242.08 (96.61%) | 2,311 → 30 (98.70%) | 159 → 74 (53.46%) | 7,680 → 360 (95.31%) |
| [H₄ chain, 8 qubits](https://github.com/unitaryfoundation/synthesis-challenge/blob/b45af82ba23a3aa023cbd30c553638cf08e2e977/submissions/h4-translated-cosets/submission.json) · [#614](https://github.com/unitaryfoundation/synthesis-challenge/pull/614) · 30 Dec | [df-reflected](https://github.com/unitaryfoundation/synthesis-challenge/blob/b45af82ba23a3aa023cbd30c553638cf08e2e977/submissions/baseline-be-h4-chain-8q-df-reflected/submission.json) | 36,649.64 → 1,647.58 (95.50%) | 2,311 → 8 (99.65%) | 159 → 84 (47.17%) | 7,680 → 384 (95.00%) |
| [H₈ chain, 16 qubits](https://github.com/unitaryfoundation/synthesis-challenge/blob/b45af82ba23a3aa023cbd30c553638cf08e2e977/submissions/h8-chain-pauli-orbits/submission.json) · [#553](https://github.com/unitaryfoundation/synthesis-challenge/pull/553) · 29 Dec | [df-reflected](https://github.com/unitaryfoundation/synthesis-challenge/blob/b45af82ba23a3aa023cbd30c553638cf08e2e977/submissions/baseline-be-h8-chain-16q-df-reflected/submission.json) | 405,189.98 → 14,510.62 (96.42%) | 8,378 → 44 (99.47%) | 409 → 212 (48.17%) | 25,088 → 1,320 (94.74%) |
| [H₈ chain, 16 qubits](https://github.com/unitaryfoundation/synthesis-challenge/blob/b45af82ba23a3aa023cbd30c553638cf08e2e977/submissions/h8-pauli-lcu-158-22-205/submission.json) · [#615](https://github.com/unitaryfoundation/synthesis-challenge/pull/615) · 30 Dec | [df-reflected](https://github.com/unitaryfoundation/synthesis-challenge/blob/b45af82ba23a3aa023cbd30c553638cf08e2e977/submissions/baseline-be-h8-chain-16q-df-reflected/submission.json) | 405,189.98 → 13,978.40 (96.55%) | 8,378 → 22 (99.74%) | 409 → 205 (49.88%) | 25,088 → 1,264 (94.96%) |
| [FeMoCo, 108 qubits, δ = 0.01 Ha](https://github.com/unitaryfoundation/synthesis-challenge/blob/b45af82ba23a3aa023cbd30c553638cf08e2e977/submissions/femoco-reiher-108q-delta1e-2-balanced-factors/submission.json) · [#582](https://github.com/unitaryfoundation/synthesis-challenge/pull/582) · 31 Dec | [df-reflected](https://github.com/unitaryfoundation/synthesis-challenge/blob/b45af82ba23a3aa023cbd30c553638cf08e2e977/submissions/baseline-be-femoco-reiher-108q-df-reflected/submission.json) | 253,881,561.91 → 27,873,709.85 (89.02%) | 345,367 → 140,566 (59.30%) | 12,705 → 17,351 (−36.57%) | 855,080 → 498,976 (41.65%) |
| [FeMoCo, 108 qubits, δ = 0.01 Ha](https://github.com/unitaryfoundation/synthesis-challenge/blob/b45af82ba23a3aa023cbd30c553638cf08e2e977/submissions/femoco-reiher-108q-delta1e-2-df-16-bit/submission.json) · [#616](https://github.com/unitaryfoundation/synthesis-challenge/pull/616) · 31 Dec | [df-reflected](https://github.com/unitaryfoundation/synthesis-challenge/blob/b45af82ba23a3aa023cbd30c553638cf08e2e977/submissions/baseline-be-femoco-reiher-108q-df-reflected/submission.json) | 253,881,561.91 → 26,717,748.77 (89.48%) | 345,367 → 131,628 (61.89%) | 12,705 → 18,095 (−42.42%) | 855,080 → 474,720 (44.48%) |
| [FeMoCo, 108 qubits, δ = 0.0008 Ha](https://github.com/unitaryfoundation/synthesis-challenge/blob/b45af82ba23a3aa023cbd30c553638cf08e2e977/submissions/femoco-reiher-108q-delta8e-4-balanced-factors/submission.json) · [#583](https://github.com/unitaryfoundation/synthesis-challenge/pull/583) · 31 Dec | [df-reflected](https://github.com/unitaryfoundation/synthesis-challenge/blob/b45af82ba23a3aa023cbd30c553638cf08e2e977/submissions/baseline-be-femoco-reiher-108q-delta8e-4-df-reflected/submission.json) | 308,522,518.51 → 33,429,396.36 (89.16%) | 418,400 → 170,574 (59.23%) | 15,083 → 19,563 (−29.70%) | 1,039,112 → 594,976 (42.74%) |
| [FeMoCo, 108 qubits, δ = 0.0008 Ha](https://github.com/unitaryfoundation/synthesis-challenge/blob/b45af82ba23a3aa023cbd30c553638cf08e2e977/submissions/femoco-reiher-108q-delta8e-4-df-18-bit/submission.json) · [#617](https://github.com/unitaryfoundation/synthesis-challenge/pull/617) · 31 Dec | [df-reflected](https://github.com/unitaryfoundation/synthesis-challenge/blob/b45af82ba23a3aa023cbd30c553638cf08e2e977/submissions/baseline-be-femoco-reiher-108q-delta8e-4-df-reflected/submission.json) | 308,522,518.51 → 31,738,594.94 (89.71%) | 418,400 → 161,024 (61.51%) | 15,083 → 19,997 (−32.58%) | 1,039,112 → 567,688 (45.37%) |

#### Hamiltonian evolution

The lattice models use 100 system qubits. All evolution tasks here use an error tolerance of $10^{-3}$. On the ring, [#618](https://github.com/unitaryfoundation/synthesis-challenge/pull/618) uses 50 ancillas to lower the T-count, while [#619](https://github.com/unitaryfoundation/synthesis-challenge/pull/619) uses none.

| Task and entry | Official reference | T-count | T-depth | Ancillas |
| --- | --- | ---: | ---: | ---: |
| [H₄, 8 qubits](https://github.com/unitaryfoundation/synthesis-challenge/blob/b45af82ba23a3aa023cbd30c553638cf08e2e977/submissions/h4-excitation-sweeps/submission.json) · [#493](https://github.com/unitaryfoundation/synthesis-challenge/pull/493) · 28 Dec | [multirate](https://github.com/unitaryfoundation/synthesis-challenge/blob/b45af82ba23a3aa023cbd30c553638cf08e2e977/submissions/baseline-h4-chain-8q-multirate/submission.json) | 66,864 → 21,844 (67.33%) | 55,946 → 2,875 (94.86%) | 0 → 4 (—) |
| [LiH, controlled, 8 qubits](https://github.com/unitaryfoundation/synthesis-challenge/blob/b45af82ba23a3aa023cbd30c553638cf08e2e977/submissions/lih-parity-echo/submission.json) · [#494](https://github.com/unitaryfoundation/synthesis-challenge/pull/494) · 28 Dec | [ancilla-fanout](https://github.com/unitaryfoundation/synthesis-challenge/blob/b45af82ba23a3aa023cbd30c553638cf08e2e977/submissions/baseline-lih-8q-ancilla-fanout/submission.json) | 19,688 → 6,221 (68.40%) | 12,126 → 1,012 (91.65%) | 3 → 3 (0.00%) |
| [Stretched N₂, 10 qubits](https://github.com/unitaryfoundation/synthesis-challenge/blob/b45af82ba23a3aa023cbd30c553638cf08e2e977/submissions/n2-excitation-sweeps/submission.json) · [#495](https://github.com/unitaryfoundation/synthesis-challenge/pull/495) · 28 Dec | [layered-pairs-1-ancilla](https://github.com/unitaryfoundation/synthesis-challenge/blob/b45af82ba23a3aa023cbd30c553638cf08e2e977/submissions/baseline-n2-stretched-10q-layered-pairs-1-ancilla/submission.json) | 35,264 → 15,791 (55.22%) | 9,630 → 4,726 (50.92%) | 1 → 1 (0.00%) |
| [Heisenberg ring](https://github.com/unitaryfoundation/synthesis-challenge/blob/b45af82ba23a3aa023cbd30c553638cf08e2e977/submissions/ring100-parallel-singlets/submission.json) · [#491](https://github.com/unitaryfoundation/synthesis-challenge/pull/491) · 28 Dec | [suzuki4-11216-steps-certified](https://github.com/unitaryfoundation/synthesis-challenge/blob/b45af82ba23a3aa023cbd30c553638cf08e2e977/submissions/baseline-heisenberg-ring-100q-suzuki4-11216-steps-certified/submission.json) | 3,333,350,336 → 731,255,840 (78.06%) | 54,689,216 → 11,723,600 (78.56%) | 0 → 50 (—) |
| [Heisenberg ring](https://github.com/unitaryfoundation/synthesis-challenge/blob/b45af82ba23a3aa023cbd30c553638cf08e2e977/submissions/ring100-paired-singlets/submission.json) · [#492](https://github.com/unitaryfoundation/synthesis-challenge/pull/492) · 28 Dec | [suzuki4-11216-steps-certified](https://github.com/unitaryfoundation/synthesis-challenge/blob/b45af82ba23a3aa023cbd30c553638cf08e2e977/submissions/baseline-heisenberg-ring-100q-suzuki4-11216-steps-certified/submission.json) | 3,333,350,336 → 946,117,840 (71.62%) | 54,689,216 → 20,640,320 (62.26%) | 0 → 0 (—) |
| [Heisenberg ring](https://github.com/unitaryfoundation/synthesis-challenge/blob/b45af82ba23a3aa023cbd30c553638cf08e2e977/submissions/ring100-transported-fields/submission.json) · [#618](https://github.com/unitaryfoundation/synthesis-challenge/pull/618) · 30 Dec | [suzuki4-11216-steps-certified](https://github.com/unitaryfoundation/synthesis-challenge/blob/b45af82ba23a3aa023cbd30c553638cf08e2e977/submissions/baseline-heisenberg-ring-100q-suzuki4-11216-steps-certified/submission.json) | 3,333,350,336 → 345,472,996 (89.64%) | 54,689,216 → 7,381,352 (86.50%) | 0 → 50 (—) |
| [Heisenberg ring](https://github.com/unitaryfoundation/synthesis-challenge/blob/b45af82ba23a3aa023cbd30c553638cf08e2e977/submissions/ring100-balanced-transport/submission.json) · [#619](https://github.com/unitaryfoundation/synthesis-challenge/pull/619) · 30 Dec | [suzuki4-11216-steps-certified](https://github.com/unitaryfoundation/synthesis-challenge/blob/b45af82ba23a3aa023cbd30c553638cf08e2e977/submissions/baseline-heisenberg-ring-100q-suzuki4-11216-steps-certified/submission.json) | 3,333,350,336 → 491,093,746 (85.27%) | 54,689,216 → 11,569,052 (78.85%) | 0 → 0 (—) |
| [Heisenberg 10 × 10](https://github.com/unitaryfoundation/synthesis-challenge/blob/b45af82ba23a3aa023cbd30c553638cf08e2e977/submissions/heisenberg-10x10-100q-plaquette-sums/submission.json) · [#595](https://github.com/unitaryfoundation/synthesis-challenge/pull/595) · 30 Dec | [o4-certified](https://github.com/unitaryfoundation/synthesis-challenge/blob/b45af82ba23a3aa023cbd30c553638cf08e2e977/submissions/baseline-heisenberg-10x10-100q-o4-certified/submission.json) | 18,336,096 → 4,297,020 (76.57%) | 384,000 → 92,690 (75.86%) | 0 → 50 (—) |
| [Heisenberg 10 × 10](https://github.com/unitaryfoundation/synthesis-challenge/blob/b45af82ba23a3aa023cbd30c553638cf08e2e977/submissions/heisenberg-10x10-100q-compressed-matchings/submission.json) · [#622](https://github.com/unitaryfoundation/synthesis-challenge/pull/622) · 30 Dec | [o4-certified](https://github.com/unitaryfoundation/synthesis-challenge/blob/b45af82ba23a3aa023cbd30c553638cf08e2e977/submissions/baseline-heisenberg-10x10-100q-o4-certified/submission.json) | 18,336,096 → 4,510,142 (75.40%) | 384,000 → 79,326 (79.34%) | 0 → 50 (—) |
| [Hubbard 10 × 5](https://github.com/unitaryfoundation/synthesis-challenge/blob/b45af82ba23a3aa023cbd30c553638cf08e2e977/submissions/hubbard-10x5-100q-weight-phasing/submission.json) · [#587](https://github.com/unitaryfoundation/synthesis-challenge/pull/587) · 30 Dec | [suzuki4-certified](https://github.com/unitaryfoundation/synthesis-challenge/blob/b45af82ba23a3aa023cbd30c553638cf08e2e977/submissions/baseline-hubbard-10x5-100q-suzuki4-certified/submission.json) | 18,419,620 → 5,061,257 (72.52%) | 2,271,580 → 318,325 (85.99%) | 0 → 40 (—) |
| [Hubbard 10 × 5](https://github.com/unitaryfoundation/synthesis-challenge/blob/b45af82ba23a3aa023cbd30c553638cf08e2e977/submissions/hubbard-10x5-100q-tuned-layers/submission.json) · [#621](https://github.com/unitaryfoundation/synthesis-challenge/pull/621) · 30 Dec | [suzuki4-certified](https://github.com/unitaryfoundation/synthesis-challenge/blob/b45af82ba23a3aa023cbd30c553638cf08e2e977/submissions/baseline-hubbard-10x5-100q-suzuki4-certified/submission.json) | 18,419,620 → 4,729,672 (74.32%) | 2,271,580 → 324,156 (85.73%) | 0 → 40 (—) |
| [Hubbard honeycomb](https://github.com/unitaryfoundation/synthesis-challenge/blob/b45af82ba23a3aa023cbd30c553638cf08e2e977/submissions/hubbard-honeycomb-100q-charge-splitting/submission.json) · [#588](https://github.com/unitaryfoundation/synthesis-challenge/pull/588) · 30 Dec | [bm4-certified](https://github.com/unitaryfoundation/synthesis-challenge/blob/b45af82ba23a3aa023cbd30c553638cf08e2e977/submissions/baseline-hubbard-honeycomb-100q-bm4-certified/submission.json) | 8,754,984 → 2,925,008 (66.59%) | 576,056 → 129,856 (77.46%) | 0 → 50 (—) |
| [Hubbard honeycomb](https://github.com/unitaryfoundation/synthesis-challenge/blob/b45af82ba23a3aa023cbd30c553638cf08e2e977/submissions/hubbard-honeycomb-100q-paired-hopping/submission.json) · [#620](https://github.com/unitaryfoundation/synthesis-challenge/pull/620) · 30 Dec | [bm4-certified](https://github.com/unitaryfoundation/synthesis-challenge/blob/b45af82ba23a3aa023cbd30c553638cf08e2e977/submissions/baseline-hubbard-honeycomb-100q-bm4-certified/submission.json) | 8,754,984 → 2,576,362 (70.57%) | 576,056 → 128,269 (77.73%) | 0 → 50 (—) |
| [Schwinger, t = 14](https://github.com/unitaryfoundation/synthesis-challenge/blob/b45af82ba23a3aa023cbd30c553638cf08e2e977/submissions/schwinger-truncated-100q-t14-charge-counters/submission.json) · [#594](https://github.com/unitaryfoundation/synthesis-challenge/pull/594) · 30 Dec | [bm4-certified](https://github.com/unitaryfoundation/synthesis-challenge/blob/b45af82ba23a3aa023cbd30c553638cf08e2e977/submissions/baseline-schwinger-truncated-100q-t14-bm4-certified/submission.json) | 94,619,936 → 52,106,560 (44.93%) | 1,804,448 → 934,284 (48.22%) | 0 → 50 (—) |
| [Schwinger, t = 14](https://github.com/unitaryfoundation/synthesis-challenge/blob/b45af82ba23a3aa023cbd30c553638cf08e2e977/submissions/schwinger-truncated-100q-t14-folded-charges/submission.json) · [#623](https://github.com/unitaryfoundation/synthesis-challenge/pull/623) · 30 Dec | [bm4-certified](https://github.com/unitaryfoundation/synthesis-challenge/blob/b45af82ba23a3aa023cbd30c553638cf08e2e977/submissions/baseline-schwinger-truncated-100q-t14-bm4-certified/submission.json) | 94,619,936 → 47,155,102 (50.16%) | 1,804,448 → 813,413 (54.92%) | 0 → 50 (—) |
| [Mixed Ising chain](https://github.com/unitaryfoundation/synthesis-challenge/blob/b45af82ba23a3aa023cbd30c553638cf08e2e977/submissions/ising-mixed-chain-100q-hamming-splitting/submission.json) · [#596](https://github.com/unitaryfoundation/synthesis-challenge/pull/596) · 30 Dec | [bm4-certified](https://github.com/unitaryfoundation/synthesis-challenge/blob/b45af82ba23a3aa023cbd30c553638cf08e2e977/submissions/baseline-ising-mixed-chain-100q-bm4-certified/submission.json) | 219,926,720 → 60,057,600 (72.69%) | 72,233,200 → 1,311,000 (98.19%) | 0 → 50 (—) |
| [Mixed Ising chain](https://github.com/unitaryfoundation/synthesis-challenge/blob/b45af82ba23a3aa023cbd30c553638cf08e2e977/submissions/ising-mixed-chain-100q-joint-counts/submission.json) · [#624](https://github.com/unitaryfoundation/synthesis-challenge/pull/624) · 30 Dec | [bm4-certified](https://github.com/unitaryfoundation/synthesis-challenge/blob/b45af82ba23a3aa023cbd30c553638cf08e2e977/submissions/baseline-ising-mixed-chain-100q-bm4-certified/submission.json) | 219,926,720 → 55,991,016 (74.54%) | 72,233,200 → 1,142,640 (98.42%) | 0 → 50 (—) |

## Perfect Lean Architecture

The [verification driver](scripts/verify_zero_axiom.c) distinguishes hypotheses
from axioms. An ordered-field law, for instance, may be an explicit hypothesis
of an axiom-free theorem. An application of the theorem still has to supply
a field satisfying that law.

| Check | What the reader can verify |
| --- | --- |
| Elaboration | Each file compiles independently with `lean -j1 -DElab.async=false`. Lexical checks restrict the declarations and options a source may introduce. |
| Module audit | `Lean.collectAxioms` returns the empty set for every constant added by the module. The driver checks the named theorems and compares declaration counts for receipts that specify synchronous elaboration. |
| Proof structure | For active proofs, `--elegance` checks resource overrides, option placement, reachability from the recorded roots and use of propositional hypotheses. |
| Kernel replay | `leanchecker --fresh` checks the compiled module. The [external check](scripts/check_export.sh) exports the transitive closure of its public theorems and submits it to `nanoda_bin` with `permitted_axioms = []`. |
| Executable arithmetic | A [source comparison](scripts/slice_verbatim.c) checks designated definitions against fresh `lean -c` output. Finite tests compare the compiled programs with reference calculations. |

### Reading a declaration record

A root is a named entry point selected for a proof. Elaboration can produce
additional public theorems. The module count also includes definitions and
generated auxiliaries. An export includes dependencies from `Init`, so different
exports may contain some of the same declarations. The source counts
include two proposition-valued instances for molecular block encoding
and three for quantum kernels, in addition to the named roots.

| Module | Roots | Source theorems | Elaborated public theorems | Module constants | Exported declarations |
| --- | ---: | ---: | ---: | ---: | ---: |
| [Molecular block encoding](certificates/molecular-block-encoding/receipts/originals.json) | 44 | 46 | 138 | 819 | 1,255 |
| [Quantum kernels](certificates/quantum-kernels/receipts/originals.json) | 8 | 11 | 94 | 607 | 1,001 |
| [Reflected factors](certificates/reflected-factors/receipts/originals.json) | 10 | 16 | 42 | 176 | 584 |
| [Block encoding](certificates/block-encoding/receipts/originals.json) | 26 | 71 | 135 | 390 | 770 |
| [Lattice phases](certificates/lattice-cohomology/receipts/originals.json) | 11 | 28 | 29 | 62 | 536 |
| [Fermion hopping](certificates/fermion-hopping/receipts/originals.json) | 8 | 31 | 40 | 99 | 462 |

## Quantum and Reversible Circuits

### Quantum Series

| Certificate | Lean 4.36.0 & ISO C99 | Runtime / Export |
| --- | --- | --- |
| [Spectral and lookup bounds](certificates/heavyweight-quantum/) | [HeavyweightQuantumBounds.lean](certificates/heavyweight-quantum/proof/HeavyweightQuantumBounds.lean) · [heavyweight_quantum_cert.c](certificates/heavyweight-quantum/c99/heavyweight_quantum_cert.c) | C99 integer check |
| [Kagome and NMR](certificates/kagome-nmr/) | [KagomeNmrBounds.lean](certificates/kagome-nmr/proof/KagomeNmrBounds.lean) · [kagome_nmr_cert.c](certificates/kagome-nmr/c99/kagome_nmr_cert.c) | C99 integer check |
| [Molecular block encoding](certificates/molecular-block-encoding/) | [Proof](certificates/molecular-block-encoding/proof/MolecularBlockEncoding.lean) · [Checker and exporter](certificates/molecular-block-encoding/c99/molecular_block_cert.c) | [OpenQASM 3.0](#replaying-the-molecular-circuits) |
| [Quantum kernels](certificates/quantum-kernels/) | [Proof](certificates/quantum-kernels/proof/QuantumKernels.lean) · [Checker and exporter](certificates/quantum-kernels/c99/quantum_kernels_cert.c) | [OpenQASM 3.0](certificates/quantum-kernels/) |
| [Block encoding on a number sector](certificates/block-encoding/) | [Proof](certificates/block-encoding/proof/BlockEncodingShift.lean) · [Checker](certificates/block-encoding/c99/block_shift_cert.c) | C99 integer check |
| [Reflected factors](certificates/reflected-factors/) | [Proof](certificates/reflected-factors/proof/ReflectedFactorBounds.lean) · [Checker](certificates/reflected-factors/c99/reflected_factors_cert.c) | C99 integer check |
| [Fermion hopping](certificates/fermion-hopping/) | [Proof](certificates/fermion-hopping/proof/FermionHopping.lean) · [Checker](certificates/fermion-hopping/c99/fermion_hopping_cert.c) | C99 integer check |
| [Lattice phases](certificates/lattice-cohomology/) | [Proof](certificates/lattice-cohomology/proof/LatticeCohomology.lean) · [Checker](certificates/lattice-cohomology/c99/lattice_cohomology_cert.c) | C99 integer check |
| [Spin exchange and phase gadgets](certificates/spin-exchange/) | [Proof](certificates/spin-exchange/proof/SpinExchange.lean) · [Checker](certificates/spin-exchange/spin_cert.c) | C99 integer check |

For mutually unbiased bases in dimension six, see the
[Tao S₆ proof](pure-math/proof/TaoS6MubCore.lean#L6969) and the
[Grassl F₆ proof](pure-math/proof/GrasslF6MubCore.lean#L7113).

### Why relative phase matters

The gates $X$ and $XZ$ both flip a classical bit. Their action on a
superposition distinguishes them. If $|\pm\rangle=(|0\rangle\pm|1\rangle)/\sqrt{2}$,
then $X|+\rangle=|+\rangle$ and $XZ|+\rangle=-|-\rangle$. These outputs
are orthogonal.

The same sign appears in Pauli multiplication. In the convention
$i^c X^x Z^z$, multiplying on the right by a word with masks $x',z'$
adds $2(z\cdot x')$ to the sum of the phase exponents modulo four.
The [Pauli calculation](certificates/spin-exchange/proof/SpinExchange.lean)
keeps this term when combining the masks.

### Exact kernels and OpenQASM 3.0

#### Six columns of a molecular Hamiltonian

The [molecular certificate](certificates/molecular-block-encoding/) starts
from the [Jordan–Wigner expansion](https://qiskit-community.github.io/qiskit-nature/tutorials/06_qubit_mappers.html#The-Jordan-Wigner-Mapping)
for H₂ at 0.735 Å in the STO-3G basis. Add the
[nuclear repulsion](https://qiskit-community.github.io/qiskit-nature/tutorials/01_electronic_structure.html#The-ElectronicEnergy-Hamiltonian)
to the identity coefficient and round each coefficient to the nearest
multiple of $d=3/128$ hartree. Call the resulting operator $H$.
With $N$ the occupation count, set

$$
H'=H-d\left[14(N-2I)^2+20(N-2I)\right].
$$

For two electrons the shift vanishes. For the vacuum it changes the
diagonal entry by $16d$. This freedom outside the sector reduces 15
Pauli terms to nine, with a total absolute weight of $64d$ in place of
$84d$. In particular, six Hadamard gates suffice to prepare a uniform
superposition over the 64 signed terms counted with multiplicity.

Write $P_j$ for the signed Pauli operator at address $j$ and let
$U=\mathrm{PREP}^{\dagger}\,\mathrm{SELECT}\,\mathrm{PREP}$.
Preparing and projecting the address register onto zero gives the block

$$
(\langle 0|\otimes I)\,U\,(|0\rangle\otimes I)
=\frac{1}{64}\sum_{j=0}^{63}P_j=\frac{H'}{64d}.
$$

On any two-electron state the
[projected operator](certificates/molecular-block-encoding/proof/MolecularBlockEncoding.lean#L2060)
acts as $H/(64d)$. For instance,
$|0101\rangle$ maps to $-\tfrac34|0101\rangle+\tfrac18|1010\rangle$
in the projected block. The rightmost bit is orbital zero.

The two states in this example span the ground-state block of $H$,
with matrix $d\begin{pmatrix}-48&8\\8&20\end{pmatrix}$. Its
[lower eigenvalue](certificates/molecular-block-encoding/proof/MolecularBlockEncoding.lean#L3872)
is $(-14-2\sqrt{305})d$, approximately $-1.146762$ hartree.
Rounding the input coefficients accounts for the difference of about
$0.00946$ hartree from the
[reference total energy](https://qiskit-community.github.io/qiskit-nature/tutorials/01_electronic_structure.html#Solving-the-ElectronicStructureProblem).
The circuit comparison uses the rounded model throughout.

#### Why the Pauli weight is minimal

Index rows and columns by the integer represented by the occupation bits.
The real linear functional

$$
F(A)=\tfrac12(-A_{3,3}-A_{12,12}-A_{5,5}+A_{10,10})
+\mathrm{Re}\,A_{10,5}
$$

only reads entries on the two-electron sector. For a diagonal Pauli
string, complementary bit patterns have equal signs if the number of
Z factors is even and opposite signs if it is odd. Exactly one of the
pairs $(3,12)$ and $(5,10)$ contributes. For any other Pauli string,
only the off-diagonal entry can contribute. Thus $|F(P)|\leq 1$ for
each of the 256 strings. Since $F(H)=(22+34+8)d$, the triangle
inequality gives a [lower bound](certificates/molecular-block-encoding/proof/MolecularBlockEncoding.lean#L2451)
of $64d$ on the sum of absolute coefficients for
every real Pauli expansion agreeing with $H$ on that sector. The nine
terms of $H'$ attain it.

#### SelectSwap and measurement feedback

In the eight-row lookup, the two high bits select a pair of rows.
The low bit controls a swap. After copying the selected value, a second
swap restores the pair before erasure. Measuring a temporary AND in
the Hadamard basis can change a relative phase. A conditional controlled Z
cancels that sign and a conditional X clears the measured qubit.
The [scalar router](certificates/molecular-block-encoding/proof/MolecularBlockEncoding.lean#L32)
records both the selected row and the sign left by the applied correction.
The C99 checker tries all $2^{23}$ valid inputs to this seven-word function.

With the work qubits initially zero, each of the two lookup outcomes
gives the same operation scaled by $1/\sqrt{2}$. The molecular circuit
uses two such measurements. Each of its
[four branch operators](certificates/molecular-block-encoding/proof/MolecularBlockEncoding.lean#L3636)
is $U/2$, so all four outcomes have probability $1/4$ and give the same normalized
state. The work qubits return to zero in every branch. The six address
qubits remain part of the output until the block projection.

The forward and reverse swaps can use a relative-phase Toffoli and its
adjoint. The [phases cancel](certificates/molecular-block-encoding/proof/MolecularBlockEncoding.lean#L1704)
across the intervening controlled operation, even when the borrowed
target starts in a superposition. The exported circuits use only
Clifford and T gates, with no angle parameters. Counting T
and its adjoint once each gives the following costs in the OpenQASM
source, before any compiler optimization.

| Circuit | Qubits | T or T† | Hadamards | Mid-circuit measurements |
| --- | ---: | ---: | ---: | ---: |
| Eight-row lookup | 7 | 16 | 8 | 0 |
| Lookup with feedback | 7 | 12 | 7 | 1 |
| Molecular block encoding | 13 | 77 | 40 | 0 |
| Molecular block encoding with feedback | 13 | 69 | 38 | 2 |

#### Replaying the molecular circuits

The [molecular checker](certificates/molecular-block-encoding/)
enumerates the six two-electron columns in the four-orbital model.
A coefficient shift reduces the absolute Pauli coefficient sum from
$63/32$ to $3/2$ hartree on that sector. The checker also tests all
8,388,608 valid word inputs to its lookup operation.

From the repository root, export the seven circuits and their exact
reference values to a new directory.

```sh
(
  set -e
  build=$(mktemp -d)
  cc -std=c99 -O2 -Wall -Wextra -Werror -pedantic-errors \
    certificates/molecular-block-encoding/c99/molecular_block_cert.c -o "$build/check"
  mkdir "$build/out"
  cd "$build/out"
  ../check --report
  ../check --emit
  ls
)
```

`exact.txt` contains the integer matrices and outcome maps.
Keep the directory private while the exporter runs. The
[export checks](scripts/test_bounds.sh) compare the file digests,
inspect the instructions and test refusal to overwrite existing files.
The [original release](https://github.com/copull-ai/proofs/tree/630c1c4320202f2bc55de98368ee5420284cdb68)
retains its own simulator comparisons and instructions.

#### Exact gate arithmetic and the temporary AND

The [circuit certificate](certificates/quantum-kernels/) represents
matrix entries by four integers and a power of two. With
$\omega=e^{i\pi/4}$, the entry is

$$
\frac{a+b\omega+c\omega^2+d\omega^3}{2^h}
\quad (a,b,c,d\in\mathbb Z,\ h\in\mathbb N).
$$

The relations $\omega^4=-1$ and $\sqrt{2}=\omega-\omega^3$ give
$1/\sqrt{2}=(\omega-\omega^3)/2$. Thus a Hadamard gate and the
phase $\omega$ of a T gate both admit exact arithmetic in this basis.

For a circuit with $h$ Hadamard gates, let $V$ be the matrix of
numerators. The [column identity](certificates/quantum-kernels/proof/QuantumKernels.lean#L2182)
$V^\dagger V=4^h I$ gives unitarity after division by $2^h$.
The [word-level theorem](certificates/quantum-kernels/proof/QuantumKernels.lean#L2280)
covers every finite instruction stream, including the empty stream. It
distinguishes an invalid opcode from a valid zero entry.

The [C99 certifier](certificates/quantum-kernels/c99/quantum_kernels_cert.c)
writes 24 OpenQASM 3.0 circuits and `exact.txt`. The 23 static circuits
on one to three qubits cover 90 basis columns and 452 matrix entries.
The remaining circuit uses measurement and feedback.

The [temporary AND](certificates/quantum-kernels/proof/QuantumKernels.lean#L2414)
illustrates why phase matters. Measuring the work qubit in the Hadamard
basis with outcome $m$ multiplies the amplitude of input $a,b$ by
$(-1)^{mab}/\sqrt{2}$. When $m=1$, a controlled Z cancels the sign
and X resets the work qubit. Both unnormalized branch maps are
$x\mapsto(x,0)/\sqrt{2}$, each with eight rows and four columns.

Run `./scripts/test_bounds.sh quantum-kernels molecular-block-encoding`
to exercise both C99 exporters with and without a runtime check for
undefined behavior. The exact calculations do not require a simulator.

### Quantum Congruent Proofs

A congruent proof connects a mathematical action with the value decoded
from a finite computation. Consider an integer $x$ and its residue
$0\le y<m$ modulo a positive integer $m$. Then $x=y$ if and only if
$0\le x<m$. A bound along a trajectory can supply this condition at
every step. A similar question arises when decoding signs, phase
exponents and work registers.

| Criterion | Question about the theorem |
| --- | --- |
| M1 · Law | Which algebraic identity governs the calculation, and over what types? |
| M2 · Boundary | Which hypothesis is necessary, or where does the conclusion fail? |
| M3 · Quantification | Which inputs, lengths and intermediate steps are covered? |
| M4 · Physical action | What is computed or preserved on the stated domain? |
| M5 · Word computation | Which scalar function implements the transition? |
| M6 · Exact readout | What does each admitted input decode to, and what happens to the work register? |
| M7 · Connection | How does the physical law imply the decoded result for the same data? |

The three examples below were introduced in v0.35. Each C99 checker includes
one unmodified scalar function emitted by Lean.

#### Block encoding on a number sector

The [sector calculation](certificates/block-encoding/) writes $A$ for twice
the original Hamiltonian and $A'$ for its centered form. For a state $v$
satisfying $Nv=nv$ and $NXv=XNv$, where $X$ is the one-body correction,
the shift gives $A'v=Av$ under the stated linearity assumptions.

A reversible lookup selects a sign. Within a row it uses the identity
$af\oplus bg=(a\oplus g)(b\oplus f)\oplus ab\oplus fg$ and reverses the two
changes of basis. The word function `pulse` interprets each of eight `UInt64`
inputs by its nonzero indicator. It forms the phase from the flipped data
bit and restores the initial work bit. The Pauli implementation starts with
zero work.

For a finite branch sum, let $U_j$ denote the decoded action and $T_j$ the
ideal signed action. The [residual theorem](certificates/block-encoding/proof/BlockEncodingShift.lean#L944)
gives

$$
Av-\sum_j p_j U_jv=A'v-\sum_j p_j T_jv .
$$

Suppose a size function $s$ bounds the residual by $\delta$. For $B\ge0$,
let $w$ be a linear functional with $w(y)\le B\,s(y)$ for every vector
$y$ and $\lvert w(T_jv)\rvert\le1$ for each branch used. The
[witness theorem](certificates/block-encoding/proof/BlockEncodingShift.lean#L1038)
then gives $\sum_j\lvert p_j\rvert\ge w(Av)-\delta B$.

#### Reflected factors

For the two-body matrix in a reflected double factorization, consider a
particle-number shift $xu^\top+ux^\top$. Here $u$ is the vectorized
identity and $n=u^\top u$. The scaled projection $P=nI-uu^\top$
satisfies $Pu=0$, so [projecting on both sides](certificates/reflected-factors/proof/ReflectedFactorBounds.lean#L158)
removes the shift.

How should a rounding error in one factor affect the choice of its
partner? For rows $A,B$, put $X=cA+sB$ and $Y=cB-sA$ with $c^2+s^2=1$
and $s\ne 0$. If rounding gives $X+E$, use $Y+(c/s)E$ as the second
target. Before rounding that target, the [change in the Gram matrix](certificates/reflected-factors/proof/ReflectedFactorBounds.lean#L209) is

$$
\frac{B^\top E+E^\top B}{s}+\frac{E^\top E}{s^2}.
$$

The terms involving $A$ cancel because $sX+cY=B$. An
[example](certificates/reflected-factors/proof/ReflectedFactorBounds.lean#L220)
shows the cross term that remains without compensation.

A [pair of reflections](certificates/reflected-factors/proof/ReflectedFactorBounds.lean#L236)
shares an inactive weight $z$. Reversing the active sign on one side
of the second reflection cancels the terms quadratic in the active
operator $D$, leaving $(4z^2-2z)I-4zD$. At $z=1/2$ the pair contributes $-2D$
before multiplication by its common weight.

For a fixed decoded probability law, let $p_0$ be the mass of the
linear branch. Let $p_j$ and $z_j$ be the mass and conditional inactive
fraction of each positive quadratic branch $j\in J_+$. Negative
quadratic branches have zero linear response. Under the
[closed-shell hypotheses](certificates/reflected-factors/proof/ReflectedFactorBounds.lean#L364),
the normalization $\alpha$ satisfies

$$
\alpha\left(p_0+4\sum_{j\in J_+}p_j z_j(1-z_j)\right)\ge e-\delta.
$$

Here $e$ is half the energy difference between the two test
states and $\delta$ bounds the error for each state. The
[digit calculation](certificates/reflected-factors/proof/ReflectedFactorBounds.lean#L413)
adds $4pza$ to an accumulator below $2^{60}$ for three unsigned
16-bit digits $p,z,a$. For finite digit lists, the
[weighted sum](certificates/reflected-factors/proof/ReflectedFactorBounds.lean#L469)
is four times the product of the three decoded values. The
[readout theorem](certificates/reflected-factors/proof/ReflectedFactorBounds.lean#L506)
applies the same bound to the resulting table.

#### Lattice phases

[Edge labels](certificates/lattice-cohomology/) given by the XOR of endpoint
spins telescope along arbitrary walks. For four edge bits the two-sign formula
for the square energy holds exactly when their XOR vanishes. This statement
concerns integer exponents before reduction modulo a phase period.

The scalar function `plaquetteWord` accepts the 32 addresses encoding four
spins and a work bit. Every larger address returns the rejection code $2^{25}$.
Assume $T_0(v)=v$ and $T_j(T_i(v))=T_{i+j}(v)$ for the integer action on
amplitudes. Starting with zero work,
[`phaseCongruence`](certificates/lattice-cohomology/proof/LatticeCohomology.lean#L390)
returns the original spins and zero work and acts on the amplitude by the
total energy of any finite sequence of squares and pairs sharing an edge.

#### Fermion hopping

For [one fixed bond](certificates/fermion-hopping/), a basis change $W$ over
the Gaussian integers satisfies $W^\dagger W=2I$. The calculation uses
signed quarter turns in the same eigenbasis. The scalar function `hopWord`
takes seven Boolean values encoded as `UInt64` digits. Its output work bit
equals the input bit exactly when uncomputation is enabled or the two
occupations agree.

Starting with zero work and enabling uncomputation,
[`hoppingEvolution`](certificates/fermion-hopping/proof/FermionHopping.lean#L316)
identifies every entry of $W^\dagger(\prod_j D_j)W$ with twice the corresponding
decoded amplitude for any finite pulse list. It proves particle number
conservation and clean work at the same time. The factor of two comes from
the normalization of $W$.

## Certificate Catalogue

The theorem links below give the hypotheses and quantifiers. Each directory
also records the inputs, the scope of the calculation and instructions for
checking it.

### Five additions

| Result | Lean source and C99 program | Scope |
| --- | --- | --- |
| [Proof export slices](certificates/ndjson-slicer/) | [ExportConeSlicerCore.lean](certificates/ndjson-slicer/proof/ExportConeSlicerCore.lean) · [export_cone_slicer_cert.c](certificates/ndjson-slicer/c99/export_cone_slicer_cert.c) | Stable numbering, dependency checks and explicit obligations at a cut. |
| [Square levels and characters](certificates/langlands-ramanujan/) | [LanglandsRamanujanShtukaBridge.lean](certificates/langlands-ramanujan/proof/LanglandsRamanujanShtukaBridge.lean) · [langlands_bridge_cert.c](certificates/langlands-ramanujan/c99/langlands_bridge_cert.c) | A character component under nonvanishing and a conditional transfer of a bound. |
| [Gaussian positivity](certificates/gaussian-positivity/) | [GaussianKernelPositivityCore.lean](certificates/gaussian-positivity/proof/GaussianKernelPositivityCore.lean) · [gaussian_kernel_cert.c](certificates/gaussian-positivity/c99/gaussian_kernel_cert.c) | Finite sums, zero tests and capped energy. |
| [Spectral bounds](certificates/heavyweight-quantum/) | [HeavyweightQuantumBounds.lean](certificates/heavyweight-quantum/proof/HeavyweightQuantumBounds.lean) · [heavyweight_quantum_cert.c](certificates/heavyweight-quantum/c99/heavyweight_quantum_cert.c) | Energy estimates and lookup prices in a finite model. |
| [Kagome and NMR](certificates/kagome-nmr/) | [KagomeNmrBounds.lean](certificates/kagome-nmr/proof/KagomeNmrBounds.lean) · [kagome_nmr_cert.c](certificates/kagome-nmr/c99/kagome_nmr_cert.c) | Colouring and scheduling bounds on two spin networks. |

### Analysis and optimization

| Result | Where to start | Scope |
| --- | --- | --- |
| [Barnard–Steinerberger autocorrelation](certificates/autocorrelation/) | [All shifts](certificates/autocorrelation/proof/BarnardSteinerbergerComplete.lean#L11946) · [Witness](certificates/autocorrelation/witness.json) · [Bernstein check](certificates/autocorrelation/verify_1c_bernstein_and_smoothing.c) | A single continuous density exceeds the 79-place threshold at every shift in $[0,1]$. Lean checks formal integrals. The [real interpretation](certificates/autocorrelation/#interpretation-over-the-reals) is given separately. |
| [Erdős minimum overlap](certificates/erdos-overlap/) | [Every shift](certificates/erdos-overlap/proof/ErdosOverlapPure.lean#L2445) | A 768-cell example has maximum overlap below $0.3808713669$. Linear interpolation uses 1,535 interior knots and two zero boundary values. |
| [Sign uncertainty in one dimension](certificates/sign-uncertainty/) | [Spline sign inequalities](certificates/sign-uncertainty/proof/SignUncertaintySplineRecord.lean#L8133) · [Real interpretation](certificates/sign-uncertainty/SPLINE.md) · [Hermite example](certificates/sign-uncertainty/#the-hermite-certificate) | For a spline with 64 pieces on $[0,16]$, Lean proves the sign conditions in an ordered field with trigonometric laws. A separate Fourier argument gives $C_{93}\le 190519/(200000\pi)<0.3032204061$. |
| [Reciprocal Fourier constant](certificates/reciprocal-fourier/) | [Both inequalities](certificates/reciprocal-fourier/proof/ReciprocalFourierBound.lean#L20343) · [C99 check](certificates/reciprocal-fourier/verify.c) | For an ordered field with trigonometric and real-line integration laws, $\mathcal C^+(4)\le 58750877409459/50000000000000$ and $C_{97a}\ge 50000000000000/58750877409459$. |
| [Lieb–Oxford bounds](certificates/lieb-oxford/) | [Screening inequalities](certificates/lieb-oxford/proof/LiebOxfordConstant.lean) | A coefficient below $1.448311$ for $N\rho_0^{1/3}$ under a density cap $\rho_0$, and one below $1.632142$ for the local cloud comparison. The analytic interpretation requires separate hypotheses. |
| [Powered descent](certificates/rocket-landing/) | [Optimality bound](certificates/rocket-landing/proof/GFoldLosslessSOCP.lean#L919) · [Interval checks](certificates/rocket-landing/proof/GFoldLosslessSOCP.lean#L5004) · [Propellant bound](certificates/rocket-landing/proof/GFoldLosslessSOCP.lean#L6214) | For a 32-step model over an order-complete field, acceptance by the interval checker implies a propellant cost below 1.0001 times a positive lower bound. |

The overlap and Hermite examples illustrate verification methods.
Their problem pages record stronger bounds.

### Combinatorics, algebra and number theory

| Result | Where to start | Scope |
| --- | --- | --- |
| [Three-sunflower-free capacity](certificates/sunflower-capacity/) | [Capacity theorem](certificates/sunflower-capacity/proof/SunflowerCapacity.lean#L67286-L67291) · [C99 check](certificates/sunflower-capacity/verify.c) | Let $f(n)$ be the maximum size of a three-sunflower-free family of subsets of $[n]$. For [all sufficiently large $n$](certificates/sunflower-capacity/proof/SunflowerCapacity.lean#L1652-L1655), $f(n)>1.5861010844^n$. The [strict cut](certificates/sunflower-capacity/proof/SunflowerCapacity.lean#L108-L110) gives $C_{49}=\limsup_{n\to\infty} f(n)^{1/n}>15861010844/10000000000=1.5861010844$. |
| [Hadamard matrix of order 2396](certificates/hadamard/) | [Witness](certificates/hadamard/proof/Hadamard2396.lean#L2451) | Robert Hanson's entries give the required row Gram identities over a commutative ring. The [previous edition](certificates/hadamard/#attribution) documents the order 2572 construction. |
| [Dense polynomial with a sparse square](certificates/dense-polynomial/) | [Exact construction](certificates/dense-polynomial/proof/DensePolynomial.lean#L2717) | All coefficients through degree $n=612628193639826002555000001$ are nonzero integers. The square has at most $M=24743548048837$ nonzero coefficients, with $M^2<n$. |
| [Degree and sensitivity](certificates/degree-sensitivity/) | [Degree bounds](certificates/degree-sensitivity/proof/DegreeSensitivity.lean) | Lower bounds on Boolean sensitivity for degrees 2 through 16 and $B_{3^k}\ge6^k$ for every natural $k$. |
| [Sum and product sets](certificates/sum-product/) | [Solymosi’s bound](certificates/sum-product/proof/SolymosiSumProduct.lean) | For $n\ge1$ distinct positive integers with sumset and product set sizes at most $m$, $n^4\le(1+\lfloor\log_2 n\rfloor)m^3$. |
| [Class group](certificates/class-group/) | [Three classes](certificates/class-group/proof/ClassGroupRank11Rank3.lean) | For discriminant $-34445223587$, the lattice certificates give 11-rank at least three under the ideal class interpretation. |
| [Euler factors and Monsky matrices](certificates/euler-hasse-selmer/) | [Coefficients](certificates/euler-hasse-selmer/proof/UnifiedBSDCrystal.lean#L1679) · [Hasse test](certificates/euler-hasse-selmer/proof/UnifiedBSDCrystal.lean#L2490) · [Prime case](certificates/euler-hasse-selmer/proof/UnifiedBSDCrystal.lean#L3159) | Formal Euler coefficients are multiplicative on coprime indices. The integer test decides $a^2\le 4p$. For primes $p\equiv3\pmod 8$, the single-prime Monsky matrix has trivial kernel. |

### Circuits and quantum models

| Result | Where to start | Scope |
| --- | --- | --- |
| [Molecular block encoding](certificates/molecular-block-encoding/) | [Sector projection](certificates/molecular-block-encoding/proof/MolecularBlockEncoding.lean#L2060) · [C99 check and exporter](certificates/molecular-block-encoding/c99/molecular_block_cert.c) | SelectSwap lookup with measurement feedback and a minimum sum of absolute Pauli coefficients for a two-electron H₂ model. |
| [Quantum kernels](certificates/quantum-kernels/) | [Local matrices](certificates/quantum-kernels/proof/QuantumKernels.lean#L2239) · [C99 check and exporter](certificates/quantum-kernels/c99/quantum_kernels_cert.c) | Exact Clifford and T gates, signed Pauli transport and measurement feedback on a temporary AND. |
| [Block encoding](certificates/block-encoding/) | [Sector shifts and lookup](certificates/block-encoding/proof/BlockEncodingShift.lean) · [C99 check](certificates/block-encoding/c99/block_shift_cert.c) | Sector invariance, reversible signed lookup, residual transfer and a conditional bound from duality. |
| [Reflected factors](certificates/reflected-factors/) | [Projection and compensation](certificates/reflected-factors/proof/ReflectedFactorBounds.lean#L147) · [C99 check](certificates/reflected-factors/c99/reflected_factors_cert.c) | Two-sided projection removes number shifts. Compensated rounding cancels the cross terms involving the first factor. A bound from duality applies at fixed probabilities and signs. |
| [Lattice phases](certificates/lattice-cohomology/) | [Cycles and counters](certificates/lattice-cohomology/proof/LatticeCohomology.lean) · [C99 check](certificates/lattice-cohomology/c99/lattice_cohomology_cert.c) | Closed walks, four- and seven-edge energies, and exact phase composition for finite tile sequences. |
| [Fermion hopping](certificates/fermion-hopping/) | [Basis change and phases](certificates/fermion-hopping/proof/FermionHopping.lean) · [C99 check](certificates/fermion-hopping/c99/fermion_hopping_cert.c) | Two-site matrix entries over Gaussian integers for a sequence of signed quarter turns, with particle number conservation and work-bit restoration. |
| [Spin exchange and phase gadgets](certificates/spin-exchange/) | [Pauli and commutator bounds](certificates/spin-exchange/proof/SpinExchange.lean) · [C99 check](certificates/spin-exchange/spin_cert.c) | Signed binary Pauli multiplication, nested commutator norm bounds, reversible phase-gadget bit identities, and 100-site Heisenberg ring gate and error tallies. |
| [EPFL circuits](certificates/epfl/) | [Results and verification](certificates/epfl/README.md) · [Six proofs](certificates/epfl/proof/) | CAVLC, 42 LUT6 at depth 5. Voter, 2,964 MAJ3 at depth 25. Square, 1,752 LUT6 at depth 115. Ten separate size or depth minima in the single-output LUT6 model. The minima apply to the stated single-output problems. |
| [EPFL majority-inverter networks](certificates/epfl-mig/) | [Networks and verification](certificates/epfl-mig/README.md) · [Arithmetic proof](certificates/epfl-mig/proof/ArithmeticCircuits.lean) | Eight majority-inverter networks total 151,767 gates against 197,201 in the fixed reference profile, a reduction of 45,434 gates, checked by exhaustive C99 evaluation or refutations with ordered positive hints. |

### Problem 1c

The rational threshold from the [autocorrelation certificate](certificates/autocorrelation/) is

```text
c = 0.4103781957225154566209597054434251857438050263112890056497048678810129421334635
```

The witness has an atom at the origin and 18 polynomial pieces of degree at
most 32. With $\varepsilon=10^{-80}$,
the smoothed probability density $F$ satisfies

$$
\int_{\mathbb R} F(x)F(x+t)\,dx\ \ge\
(1-\varepsilon)(c+\varepsilon)
=c+\varepsilon(1-c-\varepsilon)>c
\qquad (0\le t\le 1).
$$

Both endpoints are included. Run `./scripts/test_acorr.sh` to check all 71 Bernstein subintervals in C99.

## Pure Mathematics, Physics, and Reference Editions

The 146 Lean files have 144 distinct file digests. The 77 active files include
48 in `certificates/` and 29 in `pure-math/`. The 63 archived editions contain
69 Lean files across `selected/` (36), `physics/` (30) and `industrial-classic/` (3).
See the [edition guide](docs/editions.md) for a description of the examples,
their tests and their limits.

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

Dates for earlier releases link to their original commits. Each source link
opens the current copy of a file first added in that release.

| Version | Date (UTC) | Results | Selected Lean sources and C99 programs |
| --- | --- | --- | --- |
| v0.43 | 2027-01-01 | Capacity-constrained endpoint mass retention bounds for syndrome decoding, distinguished-site parity accounting for planar weight-four CSS codes, and two-arrival tagged-cycle obstructions for two-strip weight-four stabilizer codes (`[[332,2,21]]` and `[[398,2,23]]`). | [DecoderEndpointCapacity.lean](certificates/decoder-endpoint-capacity/proof/DecoderEndpointCapacity.lean) · [decoder_endpoint_capacity_cert.c](certificates/decoder-endpoint-capacity/c99/decoder_endpoint_capacity_cert.c)<br>[Parity.lean](certificates/qldpc-parity/proof/Parity.lean) · [parity_cert.c](certificates/qldpc-parity/c99/parity_cert.c) · [parity_groups.c](certificates/qldpc-parity/c99/parity_groups.c) · [parity_grid.c](certificates/qldpc-parity/c99/parity_grid.c)<br>[Routes.lean](certificates/qldpc-strip-routes/proof/Routes.lean) · [routes_cert.c](certificates/qldpc-strip-routes/c99/routes_cert.c) · [crossings.c](certificates/qldpc-strip-routes/c99/crossings.c) · [span.c](certificates/qldpc-strip-routes/c99/span.c) · [strip_structure.c](certificates/qldpc-strip-routes/c99/strip_structure.c) |
| v0.42 | [2027-01-01](https://github.com/copull-ai/proofs/commit/da712ac6400df9f794ca969e9173963012bf34e9) | Chebyshev-Fisher query efficiency bounds, coprime Grover phase-reflection identifiability, valley-filled Ziv-Zakai quantile lower bounds and adaptive stopping-tree identities for quantum amplitude estimation. | [QaeChebyshevFisherLowerBound.lean](certificates/qae-chebyshev-fisher-lower-bound/proof/QaeChebyshevFisherLowerBound.lean) · [qae_chebyshev_fisher_cert.c](certificates/qae-chebyshev-fisher-lower-bound/c99/qae_chebyshev_fisher_cert.c) · [finite_checks.c](certificates/qae-chebyshev-fisher-lower-bound/c99/finite_checks.c) · [stamp_tests.c](certificates/qae-chebyshev-fisher-lower-bound/c99/stamp_tests.c) |
| v0.41 | [2027-01-01](https://github.com/copull-ai/proofs/commit/f05cbda35cb4fe36b57d6e908aa7b0447ea32719) | Automorphic determinant-sheet reflections, radical Frobenius masks, stabilizer Renyi and Barnes-Wall floors, configuration inverse T-gate bounds, syndrome coset likelihood decisions and multi-copy magic-state stabilizer rank bounds. | [RamanujanSelbergWitnesses.lean](certificates/gln-ramanujan-selberg-witnesses/proof/RamanujanSelbergWitnesses.lean) · [ramanujan_selberg_cert.c](certificates/gln-ramanujan-selberg-witnesses/c99/ramanujan_selberg_cert.c)<br>[HeckeLandauRadical.lean](certificates/gln-hecke-landau-radical/proof/HeckeLandauRadical.lean) · [hecke_landau_cert.c](certificates/gln-hecke-landau-radical/c99/hecke_landau_cert.c)<br>[RenyiFloor.lean](certificates/stabilizer-renyi-rank3-floor/proof/RenyiFloor.lean) · [renyi_floor_cert.c](certificates/stabilizer-renyi-rank3-floor/c99/renyi_floor_cert.c)<br>[WalshShells.lean](certificates/stabilizer-short-shells/proof/WalshShells.lean) · [walsh_shells_cert.c](certificates/stabilizer-short-shells/c99/walsh_shells_cert.c)<br>[FourLines.lean](certificates/stabilizer-four-lines/proof/FourLines.lean) · [four_lines_cert.c](certificates/stabilizer-four-lines/c99/four_lines_cert.c)<br>[InverseCost.lean](certificates/stabilizer-inverse-cost/proof/InverseCost.lean) · [inverse_cost_cert.c](certificates/stabilizer-inverse-cost/c99/inverse_cost_cert.c) · [stream_cert.c](certificates/stabilizer-inverse-cost/c99/stream_cert.c)<br>[QldpcCosetRealtimeDecoder.lean](certificates/qldpc-coset-realtime-decoder/proof/QldpcCosetRealtimeDecoder.lean) · [qldpc_coset_realtime_decoder_cert.c](certificates/qldpc-coset-realtime-decoder/c99/qldpc_coset_realtime_decoder_cert.c) · [readout_bound.c](certificates/qldpc-coset-realtime-decoder/c99/readout_bound.c) · [syndrome_census.c](certificates/qldpc-coset-realtime-decoder/c99/syndrome_census.c)<br>[MagicStateStabilizerRank.lean](certificates/magic-state-stabilizer-rank/proof/MagicStateStabilizerRank.lean) · [magic_state_stabilizer_rank_cert.c](certificates/magic-state-stabilizer-rank/c99/magic_state_stabilizer_rank_cert.c) |
| v0.40 | [2027-01-01](https://github.com/copull-ai/proofs/commit/91ea409ddaf486306d98c7c034bfe899e6a852df) | Tilted toric weight-four CSS codes, two-strip planar stabilizer placements, rectangular ribbon obstructions, folded bilayer stabilizer plates and pair-partition weight-eight presentations. | [Tilted.lean](certificates/qldpc-tilted-torus/proof/Tilted.lean) · [tilted_torus_cert.c](certificates/qldpc-tilted-torus/c99/tilted_torus_cert.c) · [strip_structure.c](certificates/qldpc-tilted-torus/c99/strip_structure.c)<br>[Ribbon.lean](certificates/qldpc-folded-ribbon/proof/Ribbon.lean) · [diagonal_cover_cert.c](certificates/qldpc-folded-ribbon/c99/diagonal_cover_cert.c)<br>[Plates.lean](certificates/qldpc-bilayer-plates/proof/Plates.lean) · [plates_bilayer_cert.c](certificates/qldpc-bilayer-plates/c99/plates_bilayer_cert.c)<br>[PairedPresentations.lean](certificates/qldpc-paired-presentations/proof/PairedPresentations.lean) · [paired_gaps_cert.c](certificates/qldpc-paired-presentations/c99/paired_gaps_cert.c) · [period_wide_cert.c](certificates/qldpc-paired-presentations/c99/period_wide_cert.c) |
| v0.39 | [2026-12-31](https://github.com/copull-ai/proofs/commit/3d77d6ae9ec990ba7bae237e851003c703267c3d) | Quantum LDPC bounds, single-layer weight-four non-CSS codes, folded bilayer codes, cyclic weight-eight CSS codes, fault-tolerant schedules, heighted place-mark thresholds and a thirty-theorem proof-spine extractor. | [QldpcWeightFourAndBptBounds.lean](certificates/qldpc-bounds/proof/QldpcWeightFourAndBptBounds.lean) · [qldpc_bounds_cert.c](certificates/qldpc-bounds/c99/qldpc_bounds_cert.c)<br>[SquareCover.lean](certificates/qldpc-square-cover/proof/SquareCover.lean) · [square_cover_cert.c](certificates/qldpc-square-cover/c99/square_cover_cert.c)<br>[BilayerCodeBounds.lean](certificates/qldpc-bilayer/proof/BilayerCodeBounds.lean) · [bilayer_cert.c](certificates/qldpc-bilayer/c99/bilayer_cert.c)<br>[Code300.lean](certificates/qldpc-unrestricted/proof/Code300.lean) · [Code324.lean](certificates/qldpc-unrestricted/proof/Code324.lean) · [Code520.lean](certificates/qldpc-unrestricted/proof/Code520.lean) · [Code576.lean](certificates/qldpc-unrestricted/proof/Code576.lean) · [css_cert.c](certificates/qldpc-unrestricted/c99/css_cert.c)<br>[FtqcFullstackSystemCore.lean](certificates/ftqc-fullstack-system/proof/FtqcFullstackSystemCore.lean) · [ftqc_fullstack_cert.c](certificates/ftqc-fullstack-system/c99/ftqc_fullstack_cert.c)<br>[HeightedPlaceMarkThresholdCore.lean](certificates/heighted-place-marks/proof/HeightedPlaceMarkThresholdCore.lean) · [heighted_place_mark_cert.c](certificates/heighted-place-marks/c99/heighted_place_mark_cert.c)<br>[MellinResidueClearanceCore.lean](certificates/gln-rh-spine/proof/MellinResidueClearanceCore.lean) · [mellin_residue_cert.c](certificates/gln-rh-spine/c99/mellin_residue_cert.c) · [ndjson_spine_extractor.c](certificates/gln-rh-spine/c99/ndjson_spine_extractor.c) |
| v0.38 | [2026-12-31](https://github.com/copull-ai/proofs/commit/3794c58b929210669f9facacd3867e7830288494) | Proof export slices, square-level characters, Gaussian positivity, spectrum and lookup bounds, and two spin networks. | [ExportConeSlicerCore.lean](certificates/ndjson-slicer/proof/ExportConeSlicerCore.lean) · [export_cone_slicer_cert.c](certificates/ndjson-slicer/c99/export_cone_slicer_cert.c)<br>[LanglandsRamanujanShtukaBridge.lean](certificates/langlands-ramanujan/proof/LanglandsRamanujanShtukaBridge.lean) · [langlands_bridge_cert.c](certificates/langlands-ramanujan/c99/langlands_bridge_cert.c)<br>[GaussianKernelPositivityCore.lean](certificates/gaussian-positivity/proof/GaussianKernelPositivityCore.lean) · [gaussian_kernel_cert.c](certificates/gaussian-positivity/c99/gaussian_kernel_cert.c)<br>[HeavyweightQuantumBounds.lean](certificates/heavyweight-quantum/proof/HeavyweightQuantumBounds.lean) · [heavyweight_quantum_cert.c](certificates/heavyweight-quantum/c99/heavyweight_quantum_cert.c)<br>[KagomeNmrBounds.lean](certificates/kagome-nmr/proof/KagomeNmrBounds.lean) · [kagome_nmr_cert.c](certificates/kagome-nmr/c99/kagome_nmr_cert.c) |
| v0.37 | [2026-12-29](https://github.com/copull-ai/proofs/commit/630c1c4320202f2bc55de98368ee5420284cdb68) | SelectSwap lookup with measurement feedback and block encoding of a two-electron molecular Hamiltonian. | [MolecularBlockEncoding.lean](certificates/molecular-block-encoding/proof/MolecularBlockEncoding.lean) · [molecular_block_cert.c](certificates/molecular-block-encoding/c99/molecular_block_cert.c) |
| v0.36 | [2026-12-29](https://github.com/copull-ai/proofs/commit/d259f5f6559ee3c3d094f243cd442639eeca72f8) | Exact quantum kernels, compensated rounding of reflected factors and a lower bound of $1.5861010844$ for three-sunflower-free capacity. | [QuantumKernels.lean](certificates/quantum-kernels/proof/QuantumKernels.lean) · [quantum_kernels_cert.c](certificates/quantum-kernels/c99/quantum_kernels_cert.c)<br>[ReflectedFactorBounds.lean](certificates/reflected-factors/proof/ReflectedFactorBounds.lean) · [reflected_factors_cert.c](certificates/reflected-factors/c99/reflected_factors_cert.c) |
| v0.35 | [2026-12-29](https://github.com/copull-ai/proofs/commit/9a291e56413eb563bf17cc64ad5cde314a2d8ee5) | Number-sector shifts, lattice phases and two-site hopping. | [BlockEncodingShift.lean](certificates/block-encoding/proof/BlockEncodingShift.lean) · [block_shift_cert.c](certificates/block-encoding/c99/block_shift_cert.c)<br>[LatticeCohomology.lean](certificates/lattice-cohomology/proof/LatticeCohomology.lean) · [lattice_cohomology_cert.c](certificates/lattice-cohomology/c99/lattice_cohomology_cert.c)<br>[FermionHopping.lean](certificates/fermion-hopping/proof/FermionHopping.lean) · [fermion_hopping_cert.c](certificates/fermion-hopping/c99/fermion_hopping_cert.c) |
| v0.34 | [2026-12-28](https://github.com/copull-ai/proofs/commit/820f7604769ddb1f3f60c1e9ca75aab7ca4ee3b9) | Eight majority-inverter networks with 45,434 fewer gates in total, and spin-exchange bounds. | [ArithmeticCircuits.lean](certificates/epfl-mig/proof/ArithmeticCircuits.lean) · [product_cert.c](certificates/epfl-mig/arithmetic/product_cert.c)<br>[SpinExchange.lean](certificates/spin-exchange/proof/SpinExchange.lean) · [spin_cert.c](certificates/spin-exchange/spin_cert.c) |
| v0.33 | [2026-12-28](https://github.com/copull-ai/proofs/commit/7f9fcc250ff68fd20f6278cc2e6dbc36a1bd8489) | Euler factors, the Hasse test and the kernel of a single-prime Monsky matrix. | [UnifiedBSDCrystal.lean](certificates/euler-hasse-selmer/proof/UnifiedBSDCrystal.lean) · [bsd_euler_selmer_cert.c](certificates/euler-hasse-selmer/bsd_euler_selmer_cert.c) |
| v0.32 | [2026-12-28](https://github.com/copull-ai/proofs/commit/347b374955b8a4279525ca09f8874f16c0e3dd79) | A lower bound of $1.5749384658$ for three-sunflower-free capacity. | [SunflowerCapacity.lean](certificates/sunflower-capacity/proof/SunflowerCapacity.lean) · [verify.c](certificates/sunflower-capacity/verify.c) |
| v0.31 | [2026-12-28](https://github.com/copull-ai/proofs/commit/576578998ba19020bc11fbba1f998a4a8b4a4b6b) | A reciprocal Fourier bound at $A=4$. | [ReciprocalFourierBound.lean](certificates/reciprocal-fourier/proof/ReciprocalFourierBound.lean) · [verify.c](certificates/reciprocal-fourier/verify.c) |
| v0.30 | [2026-12-27](https://github.com/copull-ai/proofs/commit/f99f521b403abdc554bfe8ef61eec896c46ab5ae) | EPFL circuit bounds, Boolean sensitivity, Lieb–Oxford screening, sumsets and product sets, and a class group of 11-rank at least three. | [LowerBounds.lean](certificates/epfl/proof/LowerBounds.lean) · [check.c](certificates/epfl/formal/lower/check.c)<br>[DegreeSensitivity.lean](certificates/degree-sensitivity/proof/DegreeSensitivity.lean) · [degree_sensitivity_cert.c](certificates/degree-sensitivity/degree_sensitivity_cert.c)<br>[LiebOxfordConstant.lean](certificates/lieb-oxford/proof/LiebOxfordConstant.lean) · [lieb_oxford_cert.c](certificates/lieb-oxford/lieb_oxford_cert.c)<br>[SolymosiSumProduct.lean](certificates/sum-product/proof/SolymosiSumProduct.lean) · [sum_product_energy_check.c](certificates/sum-product/sum_product_energy_check.c)<br>[ClassGroupRank11Rank3.lean](certificates/class-group/proof/ClassGroupRank11Rank3.lean) · [class_group_rank_check.c](certificates/class-group/class_group_rank_check.c) |
| v0.29 | [2026-12-26](https://github.com/copull-ai/proofs/commit/4cb63c8b7a0ed6b3c0b7e1a31794e1e9b5851eb2) | A 64-piece spline for sign uncertainty and interval certificates for powered descent. | [SignUncertaintySplineRecord.lean](certificates/sign-uncertainty/proof/SignUncertaintySplineRecord.lean) · [verify_93_spline_record.c](certificates/sign-uncertainty/verify_93_spline_record.c)<br>[GFoldLosslessSOCP.lean](certificates/rocket-landing/proof/GFoldLosslessSOCP.lean) · [gfold_flight_gate.c](certificates/rocket-landing/c99/gfold_flight_gate.c) |
| v0.28 | [2026-12-26](https://github.com/copull-ai/proofs/commit/48888a0d209e351c619f125962f9de94eb2481d4) | An autocorrelation bound at every shift, a dense polynomial with sparse square, minimum overlap and a Hermite sign certificate. | [BarnardSteinerbergerComplete.lean](certificates/autocorrelation/proof/BarnardSteinerbergerComplete.lean) · [acorr_complete_check.c](certificates/autocorrelation/acorr_complete_check.c)<br>[DensePolynomial.lean](certificates/dense-polynomial/proof/DensePolynomial.lean) · [check.c](certificates/dense-polynomial/check.c)<br>[ErdosOverlapPure.lean](certificates/erdos-overlap/proof/ErdosOverlapPure.lean) · [overlap_check.c](certificates/erdos-overlap/overlap_check.c)<br>[SignUncertaintyHermiteFull.lean](certificates/sign-uncertainty/proof/SignUncertaintyHermiteFull.lean) · [SignUncertaintyHermiteFull_kernel.c](certificates/sign-uncertainty/SignUncertaintyHermiteFull_kernel.c) |
| v0.27 | [2026-12-26](https://github.com/copull-ai/proofs/commit/cb61c01baf11ddaef98d0e00040c297018fd902e) | Hadamard matrices of orders 2396 and 2572 and an autocorrelation witness. | [Hadamard2396.lean](certificates/hadamard/proof/Hadamard2396.lean)<br>[BarnardSteinerbergerLBChecked.lean](certificates/autocorrelation/proof/BarnardSteinerbergerLBChecked.lean) · [acorr_check.c](certificates/autocorrelation/acorr_check.c) |
| v0.26 | [2026-12-26](https://github.com/copull-ai/proofs/commit/6841051fb583596aa56b5c671d104d9f3c039cc5) | The Grassl obstruction for the Fourier matrix in dimension six, ordered-field models and verbatim comparison of generated functions. | [GrasslF6MubCore.lean](pure-math/proof/GrasslF6MubCore.lean) · [grassl_f6_mub_cert.c](pure-math/c99/grassl_f6_mub_cert.c)<br>[slice_verbatim.c](scripts/slice_verbatim.c) |
| v0.25 | [2026-12-25](https://github.com/copull-ai/proofs/commit/867b4823b4c8408e5e974158c8212d858252396e) | The Tao matrix in dimension six, the directed torus classification, a quartic query construction and C99 verification tools. | [TaoS6MubCore.lean](pure-math/proof/TaoS6MubCore.lean) · [tao_s6_mub_cert.c](pure-math/c99/tao_s6_mub_cert.c)<br>[OpenAiQuarticQueryCore.lean](pure-math/proof/OpenAiQuarticQueryCore.lean) · [openai_quartic_query_cert.c](pure-math/c99/openai_quartic_query_cert.c)<br>[verify_zero_axiom.c](scripts/verify_zero_axiom.c) |

## Reproducing the Lean and C99 Checks

### Reproduce the Lean checks

Use x86-64 Linux, Bash 4.3 or later, a C99 compiler, GNU coreutils and
standard POSIX tools. Install the
[official Lean 4.36.0 binaries](https://github.com/leanprover/lean4/releases/tag/v4.36.0)
once with [elan](https://github.com/leanprover/elan).

```sh
elan toolchain install leanprover/lean4:v4.36.0
```

The [toolchain file](lean-toolchain) selects this version. Its Linux
distribution includes `leanchecker`, `leanexport` (lean4export 3.1.0) and
[`nanoda_bin` 0.4.17](https://github.com/ammkrn/nanoda_lib/tree/4c544ed4099c8227f07d5de77ad1e69fb0740a27).
These checks use the tools in the distribution and the source files in this repository.

Run the commands below from the repository root. Build products go into
a temporary directory. If `/tmp` disallows execution, set `TMPDIR` to an
absolute path on a writable filesystem that permits it.

To check the molecular example and the related quantum certificates, run

```sh
./scripts/recheck.sh --strict-lexical --elegance \
    certificates/molecular-block-encoding certificates/quantum-kernels \
    certificates/block-encoding certificates/reflected-factors
```

For a short example, use `./scripts/recheck.sh physics/P01-lab-p01`.
For larger runs, choose the relevant collection.

| Selection | Command |
| --- | --- |
| All 60 files in `certificates/` | `./scripts/recheck.sh` |
| All 29 files in `pure-math/` | `./scripts/recheck.sh --strict-lexical --elegance pure-math` |
| Both collections and the 63 archived editions | `./scripts/recheck.sh --all` |

The default run is serial. Allow several hours, 16 GiB of RAM and a hard
stack limit of at least 128 MiB. With `--jobs N` alone, the wrapper limits
concurrency to one worker per 16 GiB of available memory and falls back
to a single worker when it cannot read the estimate. Both default forms
enable `--strict-lexical --elegance`. For explicit paths, specify the flags
as shown above.

The [driver](scripts/verify_zero_axiom.c) runs `leanchecker` before exporting
the transitive closure of the public theorems. The
[export script](scripts/check_export.sh) checks tool versions and the axiom
policy. The [full CI run](.github/workflows/verify-zero-axiom.yml) applies
these checks to all 89 active files. For the archived editions it runs
the module audit and `leanchecker`. The optional `--all` command extends
external replay to the archive.

### Run the C99 checks

These tests use Bash, GNU coreutils, `cmp`, `grep`, `sed`, `gzip` and a C99
compiler with UndefinedBehaviorSanitizer. The powered-descent tests require
GCC on Linux with AddressSanitizer and the GNU binutils `ld` and `nm`.
The scalar adapter test also runs a freestanding 32-bit x86 executable.

```sh
./scripts/test_scalar_shim.sh
./scripts/test_acorr.sh
bash certificates/autocorrelation/test_complete.sh
./scripts/test_certificates.sh
./scripts/test_sign_spline.sh
./scripts/test_rocket.sh
./scripts/test_bounds.sh
./scripts/test_quantum.sh
./scripts/test_gaussian.sh
./scripts/test_v039_certificates.sh
./scripts/test_v040_certificates.sh
./scripts/test_v041_certificates.sh
./scripts/test_v042_certificates.sh
./scripts/test_v043_certificates.sh
./scripts/test_bridge.sh
SANITIZE=1 ./scripts/test_bridge.sh --quick
./scripts/test_cone.sh
./scripts/check_scalar_objects.sh
./scripts/test_release.sh
sh certificates/epfl/verify.sh
sh certificates/epfl/verify.sh --ubsan
sh certificates/epfl-mig/replay.sh short
SANITIZE=1 sh certificates/epfl-mig/replay.sh short
```

The two cross-language checks require `rustc` and GNU binutils for
object inspection. Use `./scripts/test_cone.sh --zstd` with the Zstandard
headers, library and command-line tool to cover compressed input.
With the Lean toolchain installed, `./scripts/check_quantum_slices.sh`
and `./scripts/check_companion_slices.sh` compare all 104 designated
definitions from the [thirty-five entries](CONTRIBUTIONS.json) with fresh C
output. The [edition verifier](scripts/verify_edition.c) checks metadata
and file digests. Authenticate the root manifest independently before
relying on a digest comparison.

The [extended EPFL checks](certificates/epfl/#independent-checks) also use
Berkeley ABC. In the majority-inverter replay, `short` samples two groups
of inputs to `log2`. Omit `short` to cover all $2^{32}$ inputs.

Several checkers embed scalar definitions from `lean -c`. The
[comparison program](scripts/slice_verbatim.c#L164-L181) matches signatures
and bodies line by line after the initial linkage macro. Elaboration can
change the numbering of local variables in generated C. Both CI paths use
the same [settings for each module](.github/ci/slices.sh). The
[lattice example](certificates/lattice-cohomology/#reproduction) uses
synchronous elaboration. The [sector example](certificates/block-encoding/#reproduction)
uses the default elaborator with one worker.
Parsers, arithmetic adapters and handwritten reference calculations remain
part of the trusted code for the executable checks. Lean checks the proofs
independently of these programs.

### Continuous integration

Every run checks repository hygiene, tracked file digests and
[release links](scripts/check_release_history.sh). For a push or pull request,
the [selection script](.github/ci/select.sh) identifies changed proofs,
affected programs and embedded definitions. It uses `jq` for the pure
mathematics index. A manual run, an unavailable base revision or a change
to the toolchain, shared verification scripts, workflow or scalar adapter
requests the full replay.

## Integrity, Attribution, and Licensing

Run these commands in a clean checkout with full Git history.

```sh
./scripts/check_manifest.sh
./scripts/check_release_history.sh
```

The [manifest](SHA256SUMS) covers every tracked file except itself. The
history check compares each source link with the additions in its release
and confirms that the target still exists at `HEAD`. For authenticity,
obtain the commit ID independently.

[MIT](LICENSES/MIT.txt) covers the first-party material except for the
files named in [LICENSE](LICENSE). Robert Hanson’s data and the proof
for order 2396 use [CC BY 4.0](LICENSES/CC-BY-4.0.txt). See the
[matrix credits](certificates/hadamard/#attribution) for provenance.

The [Euler and Selmer proof and C99 program](certificates/euler-hasse-selmer/#licensing)
carry `LicenseRef-NatsukiYamaguchi-Academic-NC-1.0 AND CC-BY-NC-4.0`.
Six quantum proofs from versions 0.35 through 0.37 carry the
[academic and evaluation terms](LICENSES/LicenseRef-NatsukiYamaguchi-Academic-NC-1.0.txt).
Their C99 programs use MIT. The same academic terms cover ten source files
introduced in 0.38, including the four new mathematical certificates
outside the [MIT-licensed export slicer](certificates/ndjson-slicer/), eighteen source files introduced in 0.39 outside the [MIT-licensed proof-spine extractor](certificates/gln-rh-spine/), ten source files introduced in 0.40 outside the [MIT-licensed tilted-torus checkers](certificates/qldpc-tilted-torus/), twenty-five source files introduced in 0.41 outside the MIT-licensed automorphic checkers and scalar adapters, five source files plus one build file introduced in 0.42, and six source files plus one build file introduced in 0.43 outside the MIT-licensed parity and two-strip checkers.
Consult [the per-file notices](REUSE.toml) and the [contribution ledger](CONTRIBUTIONS.json).
The EPFL references retain the [upstream MIT notice](certificates/epfl/LICENSE.epfl)
and [source credits](certificates/epfl/#license-and-credits).

Cite the exact revision, file, theorem and underlying data. The
[citation file](CITATION.cff) records the release authorship.

Natsuki Yamaguchi (@CYBELYSIA) · [Copull.ai](https://github.com/copull-ai/proofs)
