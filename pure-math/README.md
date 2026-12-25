# Pure mathematics in Lean 4

This collection contains **28 standalone [Perfect Lean](https://copull.ai/perfect-lean.en.html) 4.36.0 source files** on finite constructions, quantum mutually unbiased bases, query complexity separations, colourings, and algebraic identities, plus **6 standalone pure-integer ISO C99 companion certifiers** ([c99/tao_s6_mub_cert.c](c99/tao_s6_mub_cert.c), [c99/knuth_torus_cert.c](c99/knuth_torus_cert.c), [c99/openai_quartic_query_cert.c](c99/openai_quartic_query_cert.c), [c99/erdos834_hypergraph_cert.c](c99/erdos834_hypergraph_cert.c), [c99/green14_vdw_cert.c](c99/green14_vdw_cert.c), and [c99/green22_sumprod_cert.c](c99/green22_sumprod_cert.c)) paired via our **[Congruent Proof](https://copull.ai/joint-proof.en.html)** (*合同証明* / *Kongruenzbeweis*) M5/M7 architecture. The [cross-reference table](DUPLICATES.md) links 13 more sources already present in the selected editions. Together they account for **41 distinct Lean file hashes**, and across `pure-math/` + `selected/` there are **62 distinct mathematics Lean sources** by SHA-256. Several files share definitions, proofs, or examples.

A short place to start is [E1033.lean](proof/E1033.lean#L28). Join nine independent vertices to all vertices of a matching on fourteen vertices. The resulting graph has 23 vertices and 133 edges. Every triangle has degrees 14, 10 and 10. Thus twice the degree sum is 68, just short of three times the number of vertices, 69. The [theorem](proof/E1033.lean#L36) formalizes this counterexample to the three-halves variant.

Use the definitions and hypotheses in each file when citing a result. Problem numbers point to related questions. A finite example, a bound and a solution to a general problem have different scopes. This collection makes no claim of priority, independent discovery or acceptance by another project.

## Reproduce the checks

From the repository root, with an ISO C99 compiler (`cc`) and Lean 4.36.0 available, run:

```sh
(cd pure-math && sha256sum --check --quiet SHA256SUMS)
sha256sum --check --quiet pure-math/selected.sha256
cc -std=c99 -D_XOPEN_SOURCE=700 -O2 -Wall -Wextra -Werror scripts/verify_zero_axiom.c -o /tmp/verify_zero_axiom
/tmp/verify_zero_axiom --leanchecker --strict-lexical --elegance pure-math
for f in pure-math/c99/*_cert.c; do
  cc -std=c99 -pedantic-errors -Wall -Wextra -Werror -O2 "$f" -o /tmp/cert_run && /tmp/cert_run
done
```

To check one example directly, run `lean pure-math/proof/E1033.lean`. Compile files separately. Some use the same local names.

The first two commands check the contents of this folder and the linked copies in `selected/`. The `verify_zero_axiom` C99 verifier checks each source digest, verifies zero `import` and `axiom` tokens outside comments/strings, compiles each file, and asks Lean for the axiom dependencies of every named theorem. [Scope](proof/scope.json) lists the expected sources. [Originals](receipts/originals.json) summarizes earlier checks and gives the theorem names for each file.

The records list **350 public root theorem occurrences** and **4,812 constant occurrences** across all 28 Lean files (enforced by Mandatory Gate 6 `--elegance`: zero `maxHeartbeats` overrides, zero dead declarations outside the `.olean` root cone, zero unused hypotheses, and empty axioms across all module constants). All recorded checks report zero explicit imports and empty axiom lists. Counts include repeated names in different modules. Cite a theorem by file, fully qualified name, and SHA-256.

## Quantum information & mutually unbiased bases

| Source | Statement and boundary |
| --- | --- |
| [TaoS6MubCore](proof/TaoS6MubCore.lean#L6952) | For OpenQuantumProblems/13 (mutually unbiased bases in dimension 6, closing Hypothesis `(H3) taoNoThird` on Terence Tao's isolated 6×6 complex Hadamard matrix `S_6` completely inside standalone zero-axiom Lean 4.36.0), proves over ANY ordered radical field `R` containing `√3` and `√15` (covering `ℝ`, so `ComplexOver R` covers `ℂ`) that (1) all 90 Brierley–Weigert vectors over `Z[ω, v]` are unbiased and pairwise non-orthogonal up to arbitrary phase (`tao_s6_no_third_mub_on_brierley_weigert_variety`, verified in two-way correspondence with the 5-ISA unboxed `uint64_t` Kronecker SWAR kernel `kroneckerNonOrth64`), (2) EVERY vector `u ∈ (ComplexOver R)^6` unbiased to `{I_6, S_6}` lies in the exact projective phase orbit of one of the 90 Brierley–Weigert roots (`brierley_weigert_completeness`), and (3) NO third MUB extends `{I_6, H}` for ANY matrix `H` in the full monomial + `Γ = {id, conj, T, †}` equivalence orbit of `S_6` (`h3_tao_orbit_no_orthogonal_pair`, `h3_tao_orbit_no_third_mub`; 14 public root theorems, 1319 constants, 0 axioms). Scope closes `(H3) taoNoThird` for the entire equivalence orbit of Tao's `S_6`; general dimension-6 MUB existence across arbitrary Hadamard families remains open. |
| [tao_s6_mub_cert.c](c99/tao_s6_mub_cert.c) | Pure-integer ISO C99 certifier (`0` floats, `0` `math.h`, `100.0 / 100.0 SSS`) embedding the unmodified `lean -c` 64-bit Kronecker SWAR slice (`l_TaoS6Mub_kroneckerInner64`, `l_TaoS6Mub_kroneckerNonOrth64`, 5-ISA verified): Part 1 independently checks `Z[ω, v]` exact algebra across all 90 vectors and 8,100 pairs; Part 2 runs a fixed-point Q24 integer-interval sweep over `[0, 2π)^5` (`M = 6..384`, `max_clique = 1 < 6`); Part 3 verifies bit-exact parity between the emitted Lean `uint64_t` slice and `Z[ω, v]` inner products across all 8,100 pairs. |

*Relation to [`selected/@12-lab-m12`](../selected/@12-lab-m12/):* Edition `@12-lab-m12` (`S57.lean`) formalizes a distinct 9-position reduced adaptive identification slab motivated by `S_6`, whereas `TaoS6MubCore.lean` and `tao_s6_mub_cert.c` above establish the full 90-vector Brierley–Weigert algebraic variety over `Z[ω, v]^6` and its continuous 5-torus `Q24` interval reduction.

## Query complexity & randomized-vs-quantum separation

| Source | Statement and boundary |
| --- | --- |
| [OpenAiQuarticQueryCore](proof/OpenAiQuarticQueryCore.lean#L1624) | **Clean-Room Zero-Axiom Core for Optimal Quartic Randomized-vs-Quantum Query Separation:** Motivated by the unformalized preprint *A Nearly Quartic Separation Between Randomized and Quantum Query Complexity* (October 5, 2026 in `openai/math`, Apache-2.0, refuting the STOC 2021 cubic conjecture), this clean-room standalone Lean 4.36.0 crystal (`0` imports, `0` axioms verified by `leanchecker --fresh` and `nanoda_bin`) proves across all parameters the five discrete, algebraic, and finite-tree probabilistic pillars: (1) unique out-pointer winner & topological fan-in-2 transcript local verification (`winner_unique`, `transcript_soundness_iff`), (2) exact-integer $k$-fold Forrelation Walsh–Hadamard witness separation, promise disjointness, and M7 `UInt64` soundness (`forrelation_promise_disjoint`, `forrelation_wht_witness_separation`, `m7_forrelation_wht_check64_sound`), (3) the non-transitive probabilistic-comparison tournament universal drift identity, $T$-step pivot-tree Markov expectation decay $2^T \mathbb{E}[W_T] \le W_0$, dominant-candidate miss bound $2^T \Pr[\text{miss}] \le 2m$, and `UInt64` horizon non-overflow (`tournament_drift_exact`, `tournament_expected_weight_decay`, `tournament_dominant_miss_bound`, `m7_markov_decay_horizon64_sound`), (4) Drucker–Shaltiel adaptive direct-product Bellman supermartingale and classical distinguishing margin $< 1/3$ (`adaptive_direct_product_power`, `classical_distinguishing_lt_third`), and (5) Huang's signed hypercube identity $(H'_j)^2 = j I$ in every dimension $j$ (`huang_sq_eq_dim_id`). **Exact Scope Boundary:** Continuous complex-Hilbert-space quantum amplitude amplification (Lemma 3.1), continuous Yao minimax over real simplices, and the external analytic Bansal–Sinha Forrelation lower bound (Lemma 2.1(1)) lie outside the discrete zero-axiom model and are explicitly stated as separate continuum/analytic layers. |
| [openai_quartic_query_cert.c](c99/openai_quartic_query_cert.c) | Pure-integer ISO C99 certifier (`0` floats, `0` external dependencies, `100.0 / 100.0 SSS`) embedding the unmodified `lean -c` scalar slice for all 4 `UInt64` M5 kernels (`l_OpenAiQuarticQuery_verifyMarkovDecayHorizon64`, `l_OpenAiQuarticQuery_forrelationBothCheck64`, `l_OpenAiQuarticQuery_classicalMarginCheck64`, `l_OpenAiQuarticQuery_driftIdentity4Check64`, 5-ISA verified) and cross-checking all five discrete/algebraic pillars against independent exact-integer C99 checks. |

## Finite constructions

| Source | Statement and boundary |
| --- | --- |
| [E18](proof/E18.lean#L227) | For every target from 1 through 56, at most five distinct positive divisors of 56 suffice as summands. The target 55 needs five. The proof of `practicalH 56 = 5` is specific to 56. |
| [E834](proof/E834.lean#L51) | A nine-vertex triple system has minimum degree at least seven. It admits a weak three-colouring, fails the weak two-colouring test and passes it after removing each edge or each vertex's incident edges ([Appendix A of arXiv:2512.24850](https://arxiv.org/abs/2512.24850)), paired with division-free `UInt64` M5 disjointness and edge-colouring kernels (`disjoint9_64`, `properTwoEdge64`, `properThreeEdge64`) and universal M7 equivalence theorems (`m7_disjoint9_64_iff`, `m7_properTwoEdge64_iff`, `m7_properThreeEdge64_iff`). Paired ISO C99 certifier ([c99/erdos834_hypergraph_cert.c](c99/erdos834_hypergraph_cert.c)) embeds the unmodified `lean -c` scalar slice (5-ISA verified) and checks all `2⁹` colourings, `22` edge deletions, and `9` vertex deletions with two-way bitwise oracle parity. |
| [E939](proof/E939.lean#L49) | The displayed sums for exponents seven and eight have collective gcd one. Both fail pairwise coprimality. This checks these two lists only. |
| [E1033](proof/E1033.lean#L36) | A 23-vertex counterexample to the proposed triangle degree-sum threshold `3n/2` under `4e > n²`. |
| [Knuth](proof/Knuth.lean#L6011) | Complete necessary and sufficient classification of Knuth's directed 3D torus `(Z / m Z)³` Hamiltonian arc-decomposition problem for all moduli `m ≥ 2` (`directed_torus_three_hamiltonian_cycles_iff`, `HasThreeHamiltonianCycles m ↔ 3 ≤ m`): proves `m = 2` impossibility (`cube_hamiltonian_arc_decomposition_impossible_m2`), constructs explicit decompositions into three arc-disjoint directed `m³`-cycles for all odd `m = 2k + 1 ≥ 3` and all even `m = 2k ≥ 4` (`torusRoute_hamiltonian_decomposition`), and proves full-cycle M7 soundness of a division-free unboxed `UInt64` router kernel `torusStep64` (`m7_torusStep64_full_cycle`) for all `3 ≤ m < 2²⁰`. |
| [knuth_torus_cert.c](c99/knuth_torus_cert.c) | Pure-integer ISO C99 certifier (`100.0 / 100.0 SSS`) embedding the unmodified `lean -c` division-free 64-bit router slice `l_FormalConjectures_KnuthCycles_torusStep64` (5-ISA verified): exhaustively refutes all `(3!)^8 = 1,679,616` configurations at `m = 2`, verifies bit-exact parity and single-orbit `m³` Hamiltonian cycles across odd and even `m ∈ {3..12, 16, 24, 32}` (`170,289` directed arcs), and accepts `./knuth_torus_cert <m>` for interactive testing. |

The motivating statements include the Formal Conjectures entries for Erdős [18](https://github.com/google-deepmind/formal-conjectures/blob/e59248cf36535a88c7294aab38b7e07d6efa4d07/FormalConjectures/ErdosProblems/18.lean), [834](https://github.com/google-deepmind/formal-conjectures/blob/e59248cf36535a88c7294aab38b7e07d6efa4d07/FormalConjectures/ErdosProblems/834.lean), [939](https://github.com/google-deepmind/formal-conjectures/blob/e59248cf36535a88c7294aab38b7e07d6efa4d07/FormalConjectures/ErdosProblems/939.lean) and [1033](https://github.com/google-deepmind/formal-conjectures/blob/e59248cf36535a88c7294aab38b7e07d6efa4d07/FormalConjectures/ErdosProblems/1033.lean). These files use their own representations.

## Colourings

For [Green's problem 22](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#page=14), the two numbers receiving the same colour are `x + y` and `x · y`. Both must be in the interval. The inputs satisfy `x, y ≥ 3` and may coincide.

| Source | Statement |
| --- | --- |
| [Green22Formal](proof/Green22Formal.lean#L38) | A forcing interval needs endpoint at least 9 for every positive number of colours. One colour suffices at 9. |
| [Green22Two](proof/Green22Two.lean#L187) | The exact thresholds for one and two colours are 9 and 54, paired with division-free `UInt64` M5 kernels for `{1..53}` avoidance (`avoidsPair53_64`, `m7_avoidsPair53_64_iff`) and `N = 54` 9-cycle forcing (`forced54Cycle9_64`, `m7_forced54Cycle9_64_eq_one`). |
| [Green22Three](proof/Green22Three.lean#L195) | A three-colouring avoids a match through 773, so any forcing threshold is at least 774, paired with division-free `UInt64` M5 9-limb base-4 witness kernels (`decodeBase4Mod3_64`, `colour773_64`, `avoidsPair773_64`) and universal M7 equivalence theorems (`m7_decodeBase4Mod3_64_eq`, `m7_colour773_64_eq`, `m7_avoidsPair773_64_eq_one`). |
| [green22_sumprod_cert.c](c99/green22_sumprod_cert.c) | Pure-integer ISO C99 certifier (`100.0 / 100.0 SSS`) embedding the unmodified `lean -c` scalar slices from both `Green22Two.lean` (`l_Crystal_Green22_avoidsPair53__64`, `l_Crystal_Green22_forced54Cycle9__64`) and `Green22Three.lean` (`l_Crystal_Green22_ThreeColours_colour773__64`, `l_Crystal_Green22_ThreeColours_avoidsPair773__64`, 5-ISA verified) with two-way oracle parity to certify `N_0(1) = 9`, `N_0(2) = 54`, and `N_0(3) ≥ 774` (`2,945` pairs). |

For [Green's problem 14](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#page=9), `W(3, k)` concerns progressions of length three in one colour or length `k` in the other. The mixed files give explicit lower bounds. Both sources for `k = 24` give the same bound, `W(3, 24) ≥ 593`.

| Source | Range and result |
| --- | --- |
| [Green14Small](proof/Green14Small.lean#L523) | Exact values 9, 18 and 22 for `k = 3, 4, 5` and lower bounds 46, 58, 77 and 97 for `k = 7, 8, 9, 10`, paired with division-free 128-bit (`2 × UInt64`) M5 progression kernels (`bit128_64`, `tripleZero128_64`, `monoOneRun128_64`) and M7 equivalence theorems (`m7_bit128_64_eq_maskColor`, `m7_tripleZero128_64_iff_monoAP3`, `m7_monoOneRun128_64_iff_monoAP`). The [selected source](../selected/@14-lab-m14/proof/B51.lean) covers `k = 6`. |
| [MixedFirst](proof/MixedFirst.lean) | Lower bounds for `k = 11–20` and `24`. |
| [MixedB](proof/MixedB.lean) | Lower bounds for `k = 21–27`. |
| [MixedC](proof/MixedC.lean) | Lower bounds for `k = 28–33`. |
| [MixedD](proof/MixedD.lean) | Lower bounds for `k = 34–39`. |
| [green14_vdw_cert.c](c99/green14_vdw_cert.c) | Pure-integer ISO C99 certifier (`100.0 / 100.0 SSS`) embedding the unmodified `lean -c` 128-bit (`2 × uint64_t`) scalar slice (`l_FormalConjectures_Green14Bounds_bit128__64`, `l_FormalConjectures_Green14Bounds_tripleZero128__64`, `l_FormalConjectures_Green14Bounds_monoOneRun128__64`, 5-ISA verified) with two-way bitwise oracle parity to certify exact thresholds `W(3,3) = 9, W(3,4) = 18, W(3,5) = 22, W(3,6) = 32` and lower-bound witnesses for `W(3,7)..W(3,10)`. |

## Identities of binary operations

An equation number refers to the displayed identity in the corresponding file. Compare the formula, variable order and multiplication order when consulting the [Equational Theories project](https://github.com/teorth/equational_theories) or its [order-five discussion](https://teorth.github.io/equational_theories/blueprint/order-5-austin-laws.html). Numbering can differ across enumerations.

| Source | Statement |
| --- | --- |
| [Law5206](proof/Law5206.lean#L97) | The law holds exactly when every two elements are equal. No nonemptiness hypothesis is needed. |
| [Law5359](proof/Law5359.lean#L149) | The law is equivalent to idempotence, commutativity and `y · (y · x) = x` together. There is a three-element model and no two-element model. |
| [Law6540](proof/Law6540.lean#L86) | The operation is left projection exactly when the law holds. Equality of the first variables characterizes universal validity of term equations for these operations. |
| [Law7994](proof/Law7994.lean#L404) | For `x = y · (z · ((z · (x · z)) · y))`, the smallest nontrivial finite model has size seven. |
| [Law9435](proof/Law9435.lean#L516) | For `x = y · ((y · x) · (x · (x · y)))`, the smallest nontrivial finite model has size seven. |
| [Law17260](proof/Law17260.lean#L431) | No models of sizes two through five. A separate [tree construction](proof/Law17260.lean#L702) gives a nontrivial infinite model. These results leave larger finite sizes undecided in this file. See the [separate finite construction](https://github.com/kwv-max/E17260) for context. |
| [Law26302](proof/Law26302.lean#L52) | Equation 26302 implies 168. Counterexamples separate 26302 from 3, 43 and 4512. |
| [OpenLaws](proof/OpenLaws.lean) | For each of twelve specified identities the file excludes models of sizes two, three and four. The filename records no current open-problem status. |

The following countermodels establish failures of implication at the stated sizes. Minimality would require additional arguments.

| Source | Size | Equations satisfied | Equations refuted |
| --- | ---: | --- | --- |
| [Spectrum5](proof/Spectrum5.lean) | 5 | 5099 | 5 |
| [Spectrum5g](proof/Spectrum5g.lean) | 5 | 86082 | 905134 |
| [Spectrum6](proof/Spectrum6.lean) | 6 | 42358811 | 16 |
| [Spectrum8](proof/Spectrum8.lean) | 8 | 910472 | 914612, 4512 |
| [Spectrum11](proof/Spectrum11.lean) | 11 | 3, 5099, 56085 | 5, 43 |

## Licences and attribution

Canonical website: https://copull.ai · Canonical repository: https://github.com/copull-ai/proofs

All 28 Lean 4.36.0 sources in `proof/` and all 6 ISO C99 companion certifiers in `c99/` (`tao_s6_mub_cert.c`, `knuth_torus_cert.c`, `openai_quartic_query_cert.c`, `erdos834_hypergraph_cert.c`, `green14_vdw_cert.c`, and `green22_sumprod_cert.c`) are authored by **Natsuki Yamaguchi** and distributed under our Academic and Non-Commercial Evaluation licence (`SPDX-License-Identifier: LicenseRef-NatsukiYamaguchi-Academic-NC-1.0`; full text in [../LICENSES/LicenseRef-NatsukiYamaguchi-Academic-NC-1.0.txt](../LICENSES/LicenseRef-NatsukiYamaguchi-Academic-NC-1.0.txt)). Keep each Lean source together with its adjacent `.lean.license` sidecar. Commercial production use requires a separate licence (`contact@copull.ai`), and no express or implied patent licence is granted.

References identify mathematical context and motivating conjectures. A reference does not confer rights to another publication or imply endorsement.

### Citation (`BibTeX`)

See root [../CITATION.cff](../CITATION.cff) and cite the specific `.lean` file, theorem identifier, and SHA-256 digest:

```bibtex
@software{yamaguchi2026trismegistus_puremath,
  author       = {Yamaguchi, Natsuki},
  title        = {{Project Trismegistus — Standalone Zero-Axiom Pure Mathematics in Lean 4.36.0}},
  year         = {2026},
  version      = {0.25},
  url          = {https://github.com/copull-ai/proofs/tree/main/pure-math}
}
```
