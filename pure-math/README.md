# Pure mathematics in Lean 4

This collection contains **29 standalone [Perfect Lean](https://copull.ai/perfect-lean.en.html) 4.36.0 source files** on finite constructions, mutually unbiased bases in dimension 6, discrete lemmas from query complexity, colourings, and algebraic identities, plus **7 standalone pure-integer ISO C99 companion certifiers** ([c99/tao_s6_mub_cert.c](c99/tao_s6_mub_cert.c), [c99/grassl_f6_mub_cert.c](c99/grassl_f6_mub_cert.c), [c99/knuth_torus_cert.c](c99/knuth_torus_cert.c), [c99/openai_quartic_query_cert.c](c99/openai_quartic_query_cert.c), [c99/erdos834_hypergraph_cert.c](c99/erdos834_hypergraph_cert.c), [c99/green14_vdw_cert.c](c99/green14_vdw_cert.c), and [c99/green22_sumprod_cert.c](c99/green22_sumprod_cert.c)) that embed the Lean-generated `UInt64` kernels of the corresponding proofs, following our **[Congruent Proof](https://copull.ai/joint-proof.en.html)** (*合同証明* / *Kongruenzbeweis*) method. The [cross-reference table](DUPLICATES.md) links 13 more sources already present in the selected editions. Together they account for **42 distinct Lean file hashes**, and across `pure-math/` + `selected/` there are **63 distinct mathematics Lean sources** by SHA-256. Several files share definitions, proofs, or examples.

A short place to start is [E1033.lean](proof/E1033.lean#L28). Join nine independent vertices to all vertices of a matching on fourteen vertices. The resulting graph has 23 vertices and 133 edges. Every triangle has degrees 14, 10 and 10. Thus twice the degree sum is 68, just short of three times the number of vertices, 69. The [theorem](proof/E1033.lean#L36) formalizes this counterexample to the three-halves variant.

Use the definitions and hypotheses in each file when citing a result. Problem numbers point to related questions. A finite example, a bound and a solution to a general problem have different scopes. **No file here settles an open mathematical problem:** the files formalize known results with their own definitions, none contains a bridge to an external Lean statement, and where an earlier formal proof of the same statement is known to us the entry says so. This collection makes no claim of priority, independent discovery or acceptance by another project.

## Reproduce the checks

From the repository root, on a POSIX system with a C99 compiler (`cc`) and Lean 4.36.0 available, run:

```sh
(cd pure-math && sha256sum --check --quiet SHA256SUMS)
sha256sum --check --quiet pure-math/selected.sha256
cc -std=c99 -D_XOPEN_SOURCE=700 -O2 -Wall -Wextra -Werror scripts/verify_zero_axiom.c -o /tmp/verify_zero_axiom
/tmp/verify_zero_axiom --leanchecker --strict-lexical --elegance --jobs 4 pure-math
for f in pure-math/c99/*_cert.c; do
  cc -std=c99 -pedantic-errors -Wall -Wextra -Werror -O2 "$f" -o /tmp/cert_run && /tmp/cert_run
done
cc -std=c99 -pedantic-errors -O2 -Wall -Wextra -Werror scripts/slice_verbatim.c -o /tmp/slice_verbatim
lean --root=pure-math/proof -o /tmp/Knuth.olean -c /tmp/Knuth.c pure-math/proof/Knuth.lean
/tmp/slice_verbatim pure-math/c99/knuth_torus_cert.c /tmp/Knuth.c
```

To check one example directly, run `lean pure-math/proof/E1033.lean`. Compile files separately. Some use the same local names.

The first two commands check the contents of this folder and the linked copies in `selected/`. The `verify_zero_axiom` verifier (C99 with POSIX.1-2008 process calls) compares each source with the digest, size and line count recorded in [receipts/originals.json](receipts/originals.json), rejects `import` and `axiom` tokens outside comments and strings, compiles each file with `lean -j1 -D Elab.async=false`, compares the number of module constants with the recorded `constants`, replays the module with `leanchecker --fresh`, asks Lean for the axiom dependencies of every recorded theorem and of every constant of the module, and applies Gate 6 (`--elegance`: no `maxHeartbeats` or `maxRecDepth` override, no declaration outside the cone of the recorded root theorems, no unused hypothesis). [Scope](proof/scope.json) lists the expected sources. The run takes about 15 minutes with `--jobs 4` on a 4-core/8-thread machine. Temporary files go to `$TMPDIR` (default `/tmp`). The independent Rust-kernel replay (`nanoda_bin`, Gate 5 in the root README) was run with the laboratory toolchain and is not part of the bundled verifier.

The last three commands regenerate the C code of one proof with `lean -c` and check that every function definition of the slice embedded in its certifier occurs in that output line for line. The option `--root=pure-math/proof` fixes the module name to the file name; the generated names of private functions, and therefore the digests recorded in [receipts/c99_slices.json](receipts/c99_slices.json), depend on it.

The records list **401 recorded root theorem occurrences** and **7,140 constant occurrences** across all 29 Lean files. Constants are counted with synchronous elaboration (`lean -j1 -D Elab.async=false`); Lean's default asynchronous mode generates a different number of auxiliary `match` constants for some files, while the declarations written in the sources are the same. All recorded checks report zero explicit imports and empty axiom lists. Counts include repeated names in different modules. Cite a theorem by file, fully qualified name, and SHA-256.

## Embedded Lean kernels

Eight proofs define division-free `UInt64` word kernels. `lean -c` compiles them to C functions, and each certifier embeds those function definitions unchanged, apart from a linkage macro, behind a marker comment, together with a freestanding prolog that replaces the Lean runtime header by the fixed-width primitives the kernels call (`lean_uint64_add`, `lean_uint64_sub`, `lean_uint64_mul`, `lean_uint64_shift_left`, `lean_uint64_dec_lt`, `lean_uint64_dec_le`, with the same meaning as in Lean's `lean.h`). The certifier compares the Lean kernels with an independently written exact-integer oracle on every input that it checks.

[receipts/c99_slices.json](receipts/c99_slices.json) records, for each slice, the digest of the `lean -c` output, the digest and size of the embedded region, the kernels, and a portability probe: each slice was cross-compiled for x86_64, AVR8 (ATmega328P), ARM Cortex-M0, ARM Cortex-M4 and RISC-V RV32IM, every kernel was run on 8 fixed argument tuples (natively, in simavr, and under QEMU user-mode emulation), and the output digest was the same on all five targets. That probe was made with a cross-toolchain outside this repository; it is a smoke test, not a statement about inputs outside the probe set.

What Lean proves about the kernels differs from file to file:

| Proof | Kernels | Proved about the kernels |
| --- | --- | --- |
| TaoS6MubCore | `kroneckerPair64`, `kroneckerInner64`, `kroneckerNonOrth64` | The kernel scan of all 8,100 pairs of the 90 vectors (`m5_scanAll8100Kronecker64_eq_true`) is a step in the proof of the main theorems. |
| GrasslF6MubCore | `grasslInnerRe64`, `grasslInnerIm64`, `grasslIsOrth64`, `grasslIsUnbiased64` | For all pairs of coded vectors the kernels return 1 exactly when the vectors are orthogonal, respectively unbiased (`grasslIsOrth64_iff_orth`, `grasslIsUnbiased64_iff_mub`). The main theorems do not use the kernels. |
| Knuth | `torusStep64` | For `3 ≤ m < 2²⁰` the word step equals the mathematical route, the three routes are arc-disjoint, and each is a full `m³`-cycle (`m7_torusStep64_sound`, `m7_torusStep64_arc_disjoint`, `m7_torusStep64_full_cycle`). |
| OpenAiQuarticQueryCore | `driftIdentity4Check64`, `forrelationBothCheck64`, `classicalMarginCheck64`, `verifyMarkovDecayHorizon64` | Within explicit no-overflow ranges the checkers return the value predicted by the corresponding lemma on every input that encodes the mathematical objects (`driftIdentity4Check64_always_true`, `forrelationBothCheck64_always_false`, `classicalMarginCheck64_always_true`, `m7_forrelation_wht_check64_sound`, `m7_markov_decay_horizon64_sound`). |
| E834 | `disjoint9_64`, `properTwoEdge64`, `properThreeEdge64` | Equivalence with the definitions for all words (`m7_disjoint9_64_iff`, `m7_properTwoEdge64_iff`, `m7_properThreeEdge64_iff`) and evaluation on the actual hypergraph (`m7_disjoint9_64_on_witness`, `m7_properThreeEdge64_on_witness`, `m7_properTwoEdge64_rejects_every_mask`). |
| Green14Small | `bit128_64`, `tripleZero128_64`, `monoOneRun128_64` | Equivalence with the progression predicates (`m7_bit128_64_eq_maskColor`, `m7_tripleZero128_64_iff_monoAP3`, `m7_monoOneRun128_64_iff_monoAP`) and value 0 on the four lower-bound witness colourings (`m7_tripleZero128_64_zero_on_lower_bound_witnesses`, `m7_monoOneRun128_64_zero_on_lower_bound_witnesses`). |
| Green22Two | `avoidsPair53_64`, `forced54Cycle9_64` | `m7_avoidsPair53_64_iff`, `m7_forced54Cycle9_64_eq_one`. |
| Green22Three | `decodeBase4Mod3_64`, `colour773_64`, `avoidsPair773_64` | `m7_decodeBase4Mod3_64_eq`, `m7_colour773_64_eq`, `m7_avoidsPair773_64_eq_one`. |

The certifiers are ISO C99 only (standard headers, no POSIX, no floating point). All seven build without warnings with GCC and Clang under `-std=c99 -pedantic-errors -Wall -Wextra -Werror -Wconversion -Wsign-conversion`, run clean under ASan and UBSan with identical output, and pass the bundled static scorer (`scripts/c99_gate_score.c --gate`), which measures strict-flag compilation and hygiene rather than what a program checks.

## Mutually unbiased bases in dimension 6

| Source | Statement and boundary |
| --- | --- |
| [TaoS6MubCore](proof/TaoS6MubCore.lean#L6969) | The mathematical content of Hypothesis `(H3) taoNoThird` (Brierley–Weigert 2009; kept as an explicit assumption in [`OIerYangJZ/mub6-triples-lean`](https://github.com/OIerYangJZ/mub6-triples-lean), see [Formal Conjectures issue #6918](https://github.com/google-deepmind/formal-conjectures/issues/6918)) for Terence Tao's isolated 6×6 complex Hadamard matrix `S_6`, stated with this file's own definitions over every `OrderedRadField R` (an ordered field with `√3` and `√15`; `ComplexOver R` adjoins `i`). (1) All 90 Brierley–Weigert vectors over `Z[ω, v]` are unbiased to `{I_6, S_6}` and pairwise non-orthogonal up to phase (`tao_s6_no_third_mub_on_brierley_weigert_variety`; the 8,100-pair scan is evaluated by the `UInt64` kernel `kroneckerNonOrth64`). (2) Every vector `u ∈ (ComplexOver R)^6` unbiased to `{I_6, S_6}` is a scalar multiple of one of the 90 (`brierley_weigert_completeness`). (3) No third mutually unbiased basis extends `{I_6, H}` for any matrix `H` in the monomial + `Γ = {id, conj, T, †}` orbit of `S_6` (`h3_tao_orbit_no_orthogonal_pair`, `h3_tao_orbit_no_third_mub`). (4) Non-vacuity: the file constructs the totally ordered field `Q(√3, √5)` with zero axioms, shows that it is an `OrderedRadField` (`orderedRadField_nonvacuous`, `radFieldQ_trichotomy`), and instantiates (3) at it (`h3_tao_no_third_mub_radQ`). 18 recorded root theorems, 1,787 constants, 0 axioms. **Boundary:** there is no instance for `ℝ` (it would be classical) and no proof that this file's `Mat6`, `InTaoOrbit` and MUB definitions agree with those of another project, so this is not a drop-in proof of an external `taoNoThird`; in `h3_tao_orbit_no_third_mub` the scale `d` is forced to 1 by the unit-modulus entries of orbit matrices; general dimension-6 MUB existence remains open. |
| [tao_s6_mub_cert.c](c99/tao_s6_mub_cert.c) | Pure-integer ISO C99 certifier (`0` floats, `0` `math.h`) embedding the unmodified `lean -c` kernels `l_TaoS6Mub_kroneckerInner64` and `l_TaoS6Mub_kroneckerNonOrth64`: Part 0 checks the domains of its tables; Part 1 independently checks the exact `Z[ω, v]` algebra across all 90 vectors and 8,100 pairs; Part 2 runs a fixed-point Q24 integer-interval sweep over `[0, 2π)^5` (`M = 6..384`, `max_clique = 1 < 6`); Part 3 verifies bit-exact agreement between the Lean kernels and the `Z[ω, v]` inner products across all 8,100 pairs. |
| [GrasslF6MubCore](proof/GrasslF6MubCore.lean#L7113) | Independent zero-import formalization of M. Grassl's computer-assisted analysis (2004, [arXiv:quant-ph/0406175](https://arxiv.org/abs/quant-ph/0406175)) of mutually unbiased bases containing the Fourier matrix, stated with this file's own definitions over every `OrderedF6Field R` (an ordered field with a positive `μ`, `μ^4 = 12`). (1) A vector is unbiased to `{I_6, F_2 ⊗ F_3}` exactly when it is a scalar multiple, of the right modulus, of one of 48 explicit vectors (`grassl_48_completeness`, `grassl_48_unbiased_symH1_raw_iff`). (2) If `{I_6, H, K}` are mutually unbiased with `H` in the monomial + `Γ` orbit of `F_2 ⊗ F_3` (the orbit contains `DFT_6`), no further vector is unbiased to all three, hence there is no fourth basis, at every positive normalization (`no_nineteenth_unbiased_vector_scaled_f6_orbit`, `no_fourth_mub_scaled_f6_orbit`). (3) Such triples exist (`m2_hadamard_symH1_three_mub_raw` and its variants). (4) `UInt64` kernels decide orthogonality and unbiasedness of the coded vectors (`grasslIsOrth64_iff_orth`, `grasslIsUnbiased64_iff_mub`); the main theorems do not use them. (5) Non-vacuity: the totally ordered field `Q(12^(1/4))` is constructed with zero axioms (`orderedF6Field_nonvacuous`, `f6FieldQ_trichotomy`) and (2) is instantiated at it (`no_fourth_mub_symH1_muQ`). 38 recorded root theorems, 1,818 constants, 0 axioms. **Boundary:** only the class of `F_2 ⊗ F_3` is covered, not the two-parameter Fourier family, so the hypothesis `NoQuartetThroughFourierFamily` of `mub6-triples-lean` (Jaming–Matolcsi–Móra–Szöllősi–Weiner 2009) is not discharged; there is no instance for `ℝ` and no bridge to external definitions. |
| [grassl_f6_mub_cert.c](c99/grassl_f6_mub_cert.c) | Pure-integer ISO C99 certifier (`0` floats) embedding the unmodified `lean -c` kernels `l_GrasslF6Mub_grasslInnerRe64`, `l_GrasslF6Mub_grasslInnerIm64`, `l_GrasslF6Mub_grasslIsOrth64` and `l_GrasslF6Mub_grasslIsUnbiased64`: Parts 1–2 check in exact `Z[μ, i]` arithmetic that `F_2 ⊗ F_3` and `DFT_6` are complex Hadamard matrices related by a row and column permutation, the two 3-MUB witnesses, and that the 48 vectors are distinct and unbiased; Part 3 evaluates all 2,304 inner products (300 orthogonal pairs forming exactly 16 orthonormal bases, 144 unbiased pairs, and at most 2 mutually orthogonal vectors inside the unbiased neighbourhood of any vector); Part 4 verifies bit-exact agreement of the Lean kernels with the exact ring and with an independent C oracle on all 2,304 pairs. |

*Relation to [`selected/@12-lab-m12`](../selected/@12-lab-m12/):* Edition `@12-lab-m12` (`S57.lean`) formalizes a distinct 9-position reduced adaptive identification slab motivated by `S_6`, whereas `TaoS6MubCore.lean` and `tao_s6_mub_cert.c` above establish the full 90-vector Brierley–Weigert algebraic variety over `Z[ω, v]^6` and its continuous 5-torus `Q24` interval reduction.

## Discrete lemmas from query complexity

| Source | Statement and boundary |
| --- | --- |
| [OpenAiQuarticQueryCore](proof/OpenAiQuarticQueryCore.lean#L1920) | **Discrete lemma core.** Motivated by the randomized-versus-quantum query separation material in [`openai/math`](https://github.com/openai/math); the source text was not independently checked here. The file defines neither a separating function nor `R(f)` or `Q(f)` and states no separation. It proves, with zero axioms, discrete lemmas of the kind such an argument uses: (1) uniqueness of the out-pointer winner and local verification of fan-in-2 transcripts (`winner_unique`, `transcript_soundness_iff`); (2) for the exact-integer $k$-fold Forrelation value, disjointness of the yes/no promise for all parameters and a witness pair at $(k, q) = (2, 1)$ (`forrelation_promise_disjoint`, `forrelation_wht_witness_separation`); (3) the tournament drift identity, the $T$-step Markov decay $2^T \mathbb{E}[W_T] \le W_0$ and the miss bound $2^T \Pr[\text{miss}] \le 2m$ (`tournament_drift_exact`, `tournament_expected_weight_decay`, `tournament_dominant_miss_bound`); (4) a Bellman supermartingale bound for adaptive direct products and a margin $< 1/3$ inequality (`adaptive_direct_product_power`, `classical_distinguishing_lt_third`); (5) Huang's signed hypercube identity $(H'_j)^2 = j I$ in every dimension $j$ (`huang_sq_eq_dim_id`); (6) a decision-tree lower bound for unique search among $n$ positions: against the distribution with weight $n$ on the all-zero input and weight 1 on each one-hot input, the best depth-$L$ tree has correct weight exactly $n + L$ for $L \le n$ (`search_bellmanVal_eq`), so a uniform mixture of depth-$L$ trees that is correct with probability at least $2/3$ on each of the $n + 1$ inputs has $n \le 3L$ (`search_randomized_query_lower_bound`). Four `UInt64` checkers are proved to return the predicted value whenever their inputs encode the mathematical objects within explicit no-overflow ranges (`m7_forrelation_wht_check64_sound`, `m7_markov_decay_horizon64_sound`, and three more). 25 recorded root theorems, 495 constants, 0 axioms. **Boundary:** quantum algorithms and amplitudes, Yao's minimax principle and the analytic Bansal–Sinha Forrelation bound are outside the file. |
| [openai_quartic_query_cert.c](c99/openai_quartic_query_cert.c) | Pure-integer ISO C99 certifier (`0` floats, standard C library only) embedding the unmodified `lean -c` kernels `l_OpenAiQuarticQuery_verifyMarkovDecayHorizon64`, `l_OpenAiQuarticQuery_forrelationBothCheck64`, `l_OpenAiQuarticQuery_classicalMarginCheck64` and `l_OpenAiQuarticQuery_driftIdentity4Check64`, and cross-checking the discrete lemmas against independent exact-integer computations, including the unique-search value `n + min(L, n)` by exhaustive Bellman recursion for `n ≤ 10`. |

## Finite constructions

| Source | Statement and boundary |
| --- | --- |
| [E18](proof/E18.lean#L227) | For every target from 1 through 56, at most five distinct positive divisors of 56 suffice as summands. The target 55 needs five. The proof of `practicalH 56 = 5` is specific to 56. |
| [E834](proof/E834.lean#L62) | A nine-vertex 3-uniform hypergraph with 22 edges, due to R. Li ([Appendix A of arXiv:2512.24850](https://arxiv.org/abs/2512.24850)), has minimum degree at least seven, admits a weak three-colouring, fails the weak two-colouring test and passes it after removing each edge or each vertex's incident edges (`erdos_834_ii`, stated with this file's bit-mask definitions; the related Formal Conjectures target `erdos_834.parts.ii` is stated in Mathlib terms and no bridge is included). Division-free `UInt64` kernels (`disjoint9_64`, `properTwoEdge64`, `properThreeEdge64`) are proved equivalent to the definitions for all words (`m7_disjoint9_64_iff`, `m7_properTwoEdge64_iff`, `m7_properThreeEdge64_iff`) and evaluated on the actual hypergraph: the witness colouring passes every edge, and each of the `2⁹` two-colourings is rejected by some edge (`m7_disjoint9_64_on_witness`, `m7_properThreeEdge64_on_witness`, `m7_properTwoEdge64_rejects_every_mask`). The ISO C99 certifier ([c99/erdos834_hypergraph_cert.c](c99/erdos834_hypergraph_cert.c)) embeds the unmodified `lean -c` kernels and checks all `2⁹` colourings, `22` edge deletions, and `9` vertex deletions against an independent bitwise oracle. |
| [E939](proof/E939.lean#L49) | The displayed sums for exponents seven and eight have collective gcd one. Both fail pairwise coprimality. This checks these two lists only. |
| [E1033](proof/E1033.lean#L36) | A 23-vertex counterexample to the proposed triangle degree-sum threshold `3n/2` under `4e > n²`. The related Formal Conjectures variant already has a linked formal proof; this file is an independent small witness. |
| [Knuth](proof/Knuth.lean#L6016) | Independent zero-import formalization of a solved problem: the complete classification of Knuth's directed 3D torus `(Z / m Z)³` Hamiltonian arc-decomposition problem for all moduli `m ≥ 2` (`directed_torus_three_hamiltonian_cycles_iff`, `HasThreeHamiltonianCycles m ↔ 3 ≤ m`). The file proves the impossibility at `m = 2` (`cube_hamiltonian_arc_decomposition_impossible_m2`), constructs decompositions into three arc-disjoint directed `m³`-cycles for all odd `m ≥ 3` and all even `m ≥ 4` (`torusRoute_hamiltonian_decomposition`), and proves full-cycle soundness of a division-free `UInt64` router kernel `torusStep64` (`m7_torusStep64_full_cycle`) for all `3 ≤ m < 2²⁰`. Earlier formal proofs exist and are linked from the Formal Conjectures file [`Paper/ClaudesCycles.lean`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Paper/ClaudesCycles.lean): odd `m` in [`kim-em/KnuthClaudeLean`](https://github.com/kim-em/KnuthClaudeLean), even `m` in [`PALOMAR-2026-11-29-000139`](https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-29-000139), and `m = 2` in [`PALOMAR-2026-12-18-000154`](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-18-000154). This file proves the whole classification in one place without Mathlib; it does not prove equivalence with those statements. 8 recorded root theorems, 606 constants, 0 axioms. |
| [knuth_torus_cert.c](c99/knuth_torus_cert.c) | Pure-integer ISO C99 certifier embedding the unmodified `lean -c` division-free 64-bit router `l_Crystal_KnuthCycles_torusStep64`: checks that its permutation table is exactly `S_3`, exhaustively refutes all `(3!)^8 = 1,679,616` configurations at `m = 2`, verifies bit-exact agreement with an independent router and single-orbit `m³` Hamiltonian cycles across odd and even `m ∈ {3..12, 16, 24, 32}` (`170,289` directed arcs), and accepts `./knuth_torus_cert <m> ...` for moduli `3..512`. |

The motivating statements include the Formal Conjectures entries for Erdős [18](https://github.com/google-deepmind/formal-conjectures/blob/e59248cf36535a88c7294aab38b7e07d6efa4d07/FormalConjectures/ErdosProblems/18.lean), [834](https://github.com/google-deepmind/formal-conjectures/blob/e59248cf36535a88c7294aab38b7e07d6efa4d07/FormalConjectures/ErdosProblems/834.lean), [939](https://github.com/google-deepmind/formal-conjectures/blob/e59248cf36535a88c7294aab38b7e07d6efa4d07/FormalConjectures/ErdosProblems/939.lean) and [1033](https://github.com/google-deepmind/formal-conjectures/blob/e59248cf36535a88c7294aab38b7e07d6efa4d07/FormalConjectures/ErdosProblems/1033.lean). These files use their own representations.

## Colourings

For [Green's problem 22](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#page=14), the two numbers receiving the same colour are `x + y` and `x · y`. Both must be in the interval. The inputs satisfy `x, y ≥ 3` and may coincide.

| Source | Statement |
| --- | --- |
| [Green22Formal](proof/Green22Formal.lean#L38) | A forcing interval needs endpoint at least 9 for every positive number of colours. One colour suffices at 9. The first statement has the shape of the Formal Conjectures variant `green_22.variants.lower_nine`; the argument is the bound `9 = 3 · 3 ≤ x · y ≤ N`. |
| [Green22Two](proof/Green22Two.lean#L187) | The exact thresholds for one and two colours are 9 and 54, paired with division-free `UInt64` M5 kernels for `{1..53}` avoidance (`avoidsPair53_64`, `m7_avoidsPair53_64_iff`) and `N = 54` 9-cycle forcing (`forced54Cycle9_64`, `m7_forced54Cycle9_64_eq_one`). |
| [Green22Three](proof/Green22Three.lean#L195) | A three-colouring avoids a match through 773, so any forcing threshold is at least 774, paired with division-free `UInt64` M5 9-limb base-4 witness kernels (`decodeBase4Mod3_64`, `colour773_64`, `avoidsPair773_64`) and universal M7 equivalence theorems (`m7_decodeBase4Mod3_64_eq`, `m7_colour773_64_eq`, `m7_avoidsPair773_64_eq_one`). |
| [green22_sumprod_cert.c](c99/green22_sumprod_cert.c) | Pure-integer ISO C99 certifier embedding the unmodified `lean -c` kernels from both `Green22Two.lean` (`l_Crystal_Green22_avoidsPair53__64`, `l_Crystal_Green22_forced54Cycle9__64`) and `Green22Three.lean` (`l_Crystal_Green22_ThreeColours_colour773__64`, `l_Crystal_Green22_ThreeColours_avoidsPair773__64`), compared with an independent oracle to certify `N_0(1) = 9`, `N_0(2) = 54`, and `N_0(3) ≥ 774` (`2,945` pairs). |

For [Green's problem 14](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#page=9), `W(3, k)` concerns progressions of length three in one colour or length `k` in the other. The mixed files give explicit lower bounds. Both sources for `k = 24` give the same bound, `W(3, 24) ≥ 593`.

Compared with the Formal Conjectures file [`GreensOpenProblems/14.lean`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/GreensOpenProblems/14.lean) as read on 2026-12-25: the lower bounds proved here for the 18 values `k = 21..32` and `34..39` equal the upstream `W_3_k_lower` statements, none of which carried a formal-proof link. For `k = 8` and `10..19` the upstream statements are equalities, of which these files prove only the lower-bound half. For `k = 3, 4, 5, 6, 7, 9, 20` and `33`, formal proofs were already linked upstream; for `k = 33` the bound here, `W(3, 33) ≥ 1064` (`W_3_33_lower_1064`), is weaker than the upstream `W(3, 33) > 1083`. The files use their own definitions, so filling an upstream target would additionally need a Mathlib bridge.

| Source | Range and result |
| --- | --- |
| [Green14Small](proof/Green14Small.lean#L531) | Exact values 9, 18 and 22 for `k = 3, 4, 5` (`exact_W_3_3_4_5`) and lower bounds 46, 58, 77 and 97 for `k = 7, 8, 9, 10` (`lower_bounds_W_3_7_to_10`; lower bounds only — the file does not prove that these four are the exact values), paired with division-free 128-bit (`2 × UInt64`) M5 progression kernels (`bit128_64`, `tripleZero128_64`, `monoOneRun128_64`), M7 equivalence theorems (`m7_bit128_64_eq_maskColor`, `m7_tripleZero128_64_iff_monoAP3`, `m7_monoOneRun128_64_iff_monoAP`), and their evaluation on the four lower-bound witness colourings (`m7_tripleZero128_64_zero_on_lower_bound_witnesses`, `m7_monoOneRun128_64_zero_on_lower_bound_witnesses`). The [selected source](../selected/@14-lab-m14/proof/B51.lean) covers `k = 6`. |
| [MixedFirst](proof/MixedFirst.lean) | Lower bounds for `k = 11–20` and `24`. |
| [MixedB](proof/MixedB.lean) | Lower bounds for `k = 21–27`. |
| [MixedC](proof/MixedC.lean) | Lower bounds for `k = 28–33`; for `k = 33` the bound is `1064` (`W_3_33_lower_1064`). |
| [MixedD](proof/MixedD.lean) | Lower bounds for `k = 34–39`. |
| [green14_vdw_cert.c](c99/green14_vdw_cert.c) | Pure-integer ISO C99 certifier embedding the unmodified `lean -c` 128-bit (`2 × uint64_t`) kernels (`l_Crystal_Green14Bounds_bit128__64`, `l_Crystal_Green14Bounds_tripleZero128__64`, `l_Crystal_Green14Bounds_monoOneRun128__64`), compared with an independent bitwise oracle to certify the exact thresholds `W(3,3) = 9, W(3,4) = 18, W(3,5) = 22, W(3,6) = 32` and the lower-bound witnesses for `W(3,7)..W(3,10)`. |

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
| [SmallModelExclusion](proof/SmallModelExclusion.lean) | For each of twelve specified identities the file excludes models of sizes two, three and four. Several of the twelve are already settled in the Equational Theories blueprint; the file records no open-problem status. |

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

All 29 Lean 4.36.0 sources in `proof/` and all 7 ISO C99 companion certifiers in `c99/` (`tao_s6_mub_cert.c`, `grassl_f6_mub_cert.c`, `knuth_torus_cert.c`, `openai_quartic_query_cert.c`, `erdos834_hypergraph_cert.c`, `green14_vdw_cert.c`, and `green22_sumprod_cert.c`) are authored by **Natsuki Yamaguchi** and distributed under our Academic and Non-Commercial Evaluation licence (`SPDX-License-Identifier: LicenseRef-NatsukiYamaguchi-Academic-NC-1.0`; full text in [../LICENSES/LicenseRef-NatsukiYamaguchi-Academic-NC-1.0.txt](../LICENSES/LicenseRef-NatsukiYamaguchi-Academic-NC-1.0.txt)). Keep each Lean source together with its adjacent `.lean.license` sidecar. Commercial production use requires a separate licence (`contact@copull.ai`), and no express or implied patent licence is granted.

References identify mathematical context and motivating conjectures. A reference does not confer rights to another publication or imply endorsement.

### Citation (`BibTeX`)

See root [../CITATION.cff](../CITATION.cff) and cite the specific `.lean` file, theorem identifier, and SHA-256 digest:

```bibtex
@software{yamaguchi2026trismegistus_puremath,
  author       = {Yamaguchi, Natsuki},
  title        = {{Project Trismegistus — Standalone Zero-Axiom Pure Mathematics in Lean 4.36.0}},
  year         = {2026},
  version      = {0.26},
  url          = {https://github.com/copull-ai/proofs/tree/main/pure-math}
}
```
