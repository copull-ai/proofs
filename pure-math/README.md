# Pure mathematics in Lean 4.36.0

There are 29 standalone proofs in [proof/](proof/). The
[list of SHA-256 digests](selected.sha256) identifies 13 further sources
at 14 paths in the selected editions. The two copies of `B51.lean` are identical. The files use their own
definitions. The problem numbers give context and the theorem statements
give the exact hypotheses.

A short first example is [E1033](proof/E1033.lean#L28). Join nine
independent vertices to all vertices of a matching on fourteen vertices.
The resulting graph has 23 vertices and 133 edges. Every triangle has
degrees 14, 10 and 10. Twice their sum is 68, just short of three times
the number of vertices, 69.

## Reproduce the checks

From the repository root with the [pinned Linux tools](../README.md#reproduce-the-lean-checks),
run

```sh
./scripts/recheck.sh --strict-lexical --elegance pure-math
```

The [source record](receipts/originals.json) identifies 401 named theorem
occurrences and 7,140 module constants with synchronous elaboration.
The replay checks the source digests, counts, all module constants for
axiom dependencies, and the public theorem closures with `nanoda_bin`.
Each file uses the implicit `Init` prelude. The checker imports Lean
in a separate, temporary module.

## Mutually unbiased bases in dimension 6

**Tao's isolated matrix.** [TaoS6MubCore](proof/TaoS6MubCore.lean#L6969)
works over an ordered field with square roots of 3 and 15 and adjoins
$i$. The proof establishes completeness of 90 Brierley–Weigert vectors
up to a scalar and checks 8,100 ordered pairs for nonorthogonality.
It excludes a third basis through the stated orbit of $S_6$. The
[concrete instance](proof/TaoS6MubCore.lean#L8854) uses the file's
construction of $\mathbb Q(\sqrt 3,\sqrt 5)$.

**Fourier matrix.** [GrasslF6MubCore](proof/GrasslF6MubCore.lean#L7113)
formalizes a result of [M. Grassl](https://arxiv.org/abs/quant-ph/0406175).
It classifies 48 vectors up to the specified scalar, exhibits triples
and excludes a fourth basis through the orbit of $F_2\otimes F_3$, which
includes the discrete Fourier matrix of order six. It constructs
$\mathbb Q(\sqrt[4]{12})$ and instantiates the result there
(`no_fourth_mub_symH1_muQ`).

These standalone proofs use local definitions. For the Tao case,
[a separate pull request](https://github.com/OIerYangJZ/mub6-triples-lean/pull/2)
connects the construction to Mathlib's `ℂ` and proves `taoNoThird` (H3)
as stated in [the assembly](https://github.com/OIerYangJZ/mub6-triples-lean/blob/829bd858785d2d36bb0b9033aa3e76ee8e8ed212/MUBTriples/Assembly.lean).
H1 and H2 are separate requirements for the assembly. The Grassl proof covers the
indicated orbit, leaving the full two-parameter Fourier family untreated.
See also [issue 6918](https://github.com/google-deepmind/formal-conjectures/issues/6918).
The smaller [edition 12](../selected/@12-lab-m12/) is a separate
nine-position labelling example.

## Discrete lemmas from query complexity

[OpenAiQuarticQueryCore](proof/OpenAiQuarticQueryCore.lean#L1920) gives
discrete estimates including a randomized search lower bound under the
file's hypotheses. The motivating topic is the randomized versus quantum
query separation in [Family 284](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/CONTENTS.md#L7093-L7102).
The signed-cube identity occurs in the proof of Lemma A.4 in the
[5 October 2026 manuscript, p. 16](https://github.com/openai/math/raw/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/A-Nearly-Quartic-Separation-Between-Randomized-and-Quantum-Query-Complexity-October-5-2026/quartic-query-separation.pdf#page=16).
The [source comments](proof/OpenAiQuarticQueryCore.lean#L28) use the numbering 6.3.
The file does not construct a separating function or prove a separation.

## Finite constructions

| Source | Statement and boundary |
| --- | --- |
| [E18](proof/E18.lean#L227) | For every target from 1 through 56, at most five distinct positive divisors of 56 suffice as summands. The target 55 needs five. The proof of `practicalH 56 = 5` is specific to 56. See also [a separate formalization](https://github.com/AlperTheKing/formal-conjectures/blob/fae83fbe5662aa759b8570ca7d04bb118da64f1d/FormalConjectures/ErdosProblems/18.lean#L299-L305). |
| [E834](proof/E834.lean#L62) | A nine-vertex 3-uniform hypergraph with 22 edges, due to R. Li ([source](https://arxiv.org/abs/2512.24850), Appendix A). It has minimum degree at least seven. It admits a weak three-colouring, fails the weak two-colouring test and passes it after removing each edge or each vertex’s incident edges. The proof uses local bit-mask definitions. See also [a separate formalization](https://github.com/liuhua3251/erdos-834-hypergraph-critical/blob/08658b6e89ed7c474f6a4e185aa9ee9b11436e17/Solution.lean#L35) of the same example. |
| [E939](proof/E939.lean#L49) | The displayed sums for exponents seven and eight have collective gcd one. Both fail pairwise coprimality. This checks these two lists only. See [a separate proof](https://github.com/ChironTheCentaur/formal-conjectures-proofs/blob/1b6a767a78688d7b6eec732ea62e65cc127d3fb7/FormalConjecturesProofs/Erdos939PowerfulSumsFC.lean#L505-L531) for the corresponding existence statements. |
| [E1033](proof/E1033.lean#L36) | A 23-vertex counterexample to the proposed triangle degree-sum threshold `3n/2` under `4e > n²`. The [linked proof](https://github.com/8xp4jtb47i5h/erdos1033-lean/blob/84b6097273d609e4f0494b027c95421f7f72f6f2/Solution.lean#L20) of the related Formal Conjectures variant uses 61 vertices. |
| [Knuth](proof/Knuth.lean#L6016) | The directed torus of dimension three admits a decomposition into three Hamiltonian cycles exactly for `m ≥ 3` among `m ≥ 2`. The file treats both parities and the obstruction at two. Earlier formal proofs cover [odd orders](https://api.github.com/repositories/1173344620) (kim-em), [even orders from four](https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-29-000139&version=1) and [order two](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-18-000154&version=1). Equivalence with those formal statements is outside this development. |

The motivating statements include the Formal Conjectures entries for Erdős [18](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/ErdosProblems/18.lean), [834](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/ErdosProblems/834.lean), [939](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/ErdosProblems/939.lean) and [1033](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/ErdosProblems/1033.lean). These files use their own representations.

## Colourings

For [Green's problem 22](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#page=14), the two numbers receiving the same colour are `x + y` and `x · y`. Both must be in the interval. The inputs satisfy `x, y ≥ 3` and may coincide.

| Source | Statement |
| --- | --- |
| [Green22Formal](proof/Green22Formal.lean#L38) | A forcing interval needs endpoint at least 9 for every positive number of colours. One colour suffices at 9. The first statement has the shape of the Formal Conjectures variant `green_22.variants.lower_nine`. The argument is the bound `9 = 3 · 3 ≤ x · y ≤ N`. |
| [Green22Two](proof/Green22Two.lean#L187) | The exact thresholds for one and two colours are 9 and 54. |
| [Green22Three](proof/Green22Three.lean#L195) | A three-colouring avoids a match through 773, so any forcing threshold is at least 774. |

For [Green's problem 14](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#page=9), `W(3, k)` concerns progressions of length three in one colour or length `k` in the other. The mixed files give explicit lower bounds. Both sources for `k = 24` give the same bound, `W(3, 24) ≥ 593`.

The lower bounds here for `k = 21–32` and `34–39` match the
[named statements in Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/GreensOpenProblems/14.lean#L275-L378).
The formal predicates remain separate. Several stronger examples are known.

* The [notes for 29 and 30](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/GreensOpenProblems/14.lean#L324-L337) give 869 and 904.
* [Roland's colourings](https://github.com/rodrigueroland/palomar-vdw-w3-31-to-37/blob/873a9ee15d408bfef7451e2b9323d9f210ffea00/StandaloneKernelCerts.lean#L41-L94)
  for `k = 31–37` give lower bounds 955, 1015, 1089, 1151, 1213, 1268 and 1342.
  At `k = 33` compare 1064 here, 1084 in the [linked statement](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/GreensOpenProblems/14.lean#L349-L354)
  and 1089 from that colouring. The [source comment](proof/MixedC.lean#L349)
  describes an earlier comparison.
* For `k = 8` see also [a proof of the exact value 58](https://github.com/kbuehler17/vdw-3-8-lean/tree/be7a7c56d61515fab5931690603b5c8359cccc7a).

| Source | Range and result |
| --- | --- |
| [Green14Small](proof/Green14Small.lean#L531) | Exact values 9, 18 and 22 for `k = 3, 4, 5` (`exact_W_3_3_4_5`) and lower bounds 46, 58, 77 and 97 for `k = 7, 8, 9, 10` (`lower_bounds_W_3_7_to_10`). The latter four results are lower bounds only. |
| [MixedFirst](proof/MixedFirst.lean) | Lower bounds for `k = 11–20` and `24`. |
| [MixedB](proof/MixedB.lean) | Lower bounds for `k = 21–27`. |
| [MixedC](proof/MixedC.lean) | Lower bounds for `k = 28–33`. For `k = 33` the bound is `1064` (`W_3_33_lower_1064`). |
| [MixedD](proof/MixedD.lean) | Lower bounds for `k = 34–39`. |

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
| [SmallModelExclusion](proof/SmallModelExclusion.lean) | For each of twelve specified identities the file excludes models of sizes two, three and four. Several of the twelve are already settled in the Equational Theories blueprint. The file records no open-problem status. |

The following countermodels establish failures of implication at the stated sizes. Minimality would require additional arguments.

| Source | Size | Equations satisfied | Equations refuted |
| --- | ---: | --- | --- |
| [Spectrum5](proof/Spectrum5.lean) | 5 | 5099 | 5 |
| [Spectrum5g](proof/Spectrum5g.lean) | 5 | 86082 | 905134 |
| [Spectrum6](proof/Spectrum6.lean) | 6 | 42358811 | 16 |
| [Spectrum8](proof/Spectrum8.lean) | 8 | 910472 | 914612, 4512 |
| [Spectrum11](proof/Spectrum11.lean) | 11 | 3, 5099, 56085 | 5, 43 |

## Executable examples and their trusted code

Seven [ISO C99 programs](c99/) include 68 function definitions from eight
Lean modules. [The slice check](../scripts/slice_verbatim.c) compares the
definitions against fresh `lean -c` output line by line, allowing a
linkage macro. This checks provenance of the functions. The surrounding
drivers and [scalar adapter](c99/scalar_shim.h) are handwritten. Executing
a program relies on those components, the compiler and the target
architecture. Lean verifies the stated word-level laws in its own model.

The adapter represents the supported scalar `Nat` and `Int` intermediates
as residues modulo $2^{64}$. On ILP32, conversion to a 64-bit word keeps
both halves. Narrowing occurs only at the destination width, including
platform-sized `USize`. General arbitrary-precision arithmetic, heap
objects and reference counting are outside this adapter. In particular,
a right shift of the low word alone cannot recover discarded high bits
of a larger integer.

From the repository root on x86-64 Linux, run

```sh
./scripts/test_scalar_shim.sh
work=$(mktemp -d)
for source in pure-math/c99/*_cert.c; do
  cc -std=c99 -O2 -Wall -Wextra -Werror -pedantic-errors "$source" -o "$work/check"
  "$work/check" || exit 1
done
```

The adapter test runs a native executable and a freestanding i386
executable. The latter requires a kernel with 32-bit process support.
[Slice digests](receipts/c99_slices.json) include a separate hash for
the adapter.

The [hypergraph checker](c99/erdos834_hypergraph_cert.c) checks one
fixed two-colouring per deletion, covering all 22 edges and nine
vertices. It rules out all 512 two-colourings of the full hypergraph.
The [progression checker](c99/green14_vdw_cert.c) verifies fixed
colourings and exhaustively checks the four upper bounds for
`k = 3, 4, 5, 6`. The case `W(3, 6) = 32` uses the
[31-position colouring](../selected/@04-lab-m04/proof/B51.lean#L2028)
in a separate Lean module.

### Word-level statements

| Module | Operations | What Lean proves |
| --- | --- | --- |
| TaoS6MubCore | `kroneckerPair64`, `kroneckerInner64`, `kroneckerNonOrth64` | The kernel scan of all 8,100 pairs of the 90 vectors (`m5_scanAll8100Kronecker64_eq_true`) is a step in the proof of the main theorems. |
| GrasslF6MubCore | `grasslInnerRe64`, `grasslInnerIm64`, `grasslIsOrth64`, `grasslIsUnbiased64` | For all pairs of coded vectors the kernels return 1 exactly when the vectors are orthogonal, respectively unbiased (`grasslIsOrth64_iff_orth`, `grasslIsUnbiased64_iff_mub`). The main theorems do not use the kernels. |
| Knuth | `torusStep64` | For `3 ≤ m < 2²⁰` the word step equals the mathematical route, the three routes are arc-disjoint, and each is a full `m³`-cycle (`m7_torusStep64_sound`, `m7_torusStep64_arc_disjoint`, `m7_torusStep64_full_cycle`). |
| OpenAiQuarticQueryCore | `driftIdentity4Check64`, `forrelationBothCheck64`, `classicalMarginCheck64`, `verifyMarkovDecayHorizon64` | Within explicit no-overflow ranges the checkers return the value predicted by the corresponding lemma on every input that encodes the mathematical objects (`driftIdentity4Check64_always_true`, `forrelationBothCheck64_always_false`, `classicalMarginCheck64_always_true`, `m7_forrelation_wht_check64_sound`, `m7_markov_decay_horizon64_sound`). |
| E834 | `disjoint9_64`, `properTwoEdge64`, `properThreeEdge64` | The disjointness equivalence requires a first mask below 512. The colouring equivalences require an edge mask below 512. The three-colour equivalence also requires the sum of the two colour masks to be below $2^{64}$. See `m7_disjoint9_64_iff`, `m7_properTwoEdge64_iff`, `m7_properThreeEdge64_iff`. The witness checks use nine-bit masks (`m7_disjoint9_64_on_witness`, `m7_properThreeEdge64_on_witness`, `m7_properTwoEdge64_rejects_every_mask`). |
| Green14Small | `bit128_64`, `tripleZero128_64`, `monoOneRun128_64` | Equivalence within the 128-bit mask, with run length at most 128 (`m7_bit128_64_eq_maskColor`, `m7_tripleZero128_64_iff_monoAP3`, `m7_monoOneRun128_64_iff_monoAP`) and value 0 on the four lower-bound witness colourings (`m7_tripleZero128_64_zero_on_lower_bound_witnesses`, `m7_monoOneRun128_64_zero_on_lower_bound_witnesses`). |
| Green22Two | `avoidsPair53_64`, `forced54Cycle9_64` | `m7_avoidsPair53_64_iff`, `m7_forced54Cycle9_64_eq_one`. |
| Green22Three | `decodeBase4Mod3_64`, `colour773_64`, `avoidsPair773_64` | `m7_decodeBase4Mod3_64_eq`, `m7_colour773_64_eq`, `m7_avoidsPair773_64_eq_one`. |

[MIT license](../LICENSES/MIT.txt) · [Citation](../CITATION.cff)
