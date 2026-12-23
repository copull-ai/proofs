# Pure mathematics in Lean 4

This collection contains **26 standalone source files** on finite constructions, colourings and algebraic identities. The [cross-reference table](DUPLICATES.md) links 13 more sources already present in the selected editions. Together they account for 39 distinct file hashes. Several files share definitions, proofs or examples.

A short place to start is [E1033.lean](proof/E1033.lean#L21). Join nine independent vertices to all vertices of a matching on fourteen vertices. The resulting graph has 23 vertices and 133 edges. Every triangle has degrees 14, 10 and 10. Thus twice the degree sum is 68, just short of three times the number of vertices, 69. The [theorem](proof/E1033.lean#L36) formalizes this counterexample to the three-halves variant.

Use the definitions and hypotheses in each file when citing a result. Problem numbers point to related questions. A finite example, a bound and a solution to a general problem have different scopes. This collection makes no claim of priority, independent discovery or acceptance by another project.

## Reproduce the checks

From the repository root, with Python 3 and Lean 4.36.0 available, run

```sh
(cd pure-math && sha256sum --check --quiet SHA256SUMS)
sha256sum --check --quiet pure-math/selected.sha256
python3 scripts/verify_zero_axiom.py pure-math
```

To check one example directly, run `lean pure-math/proof/E1033.lean`. Compile files separately. Some use the same local names.

The first two commands check the contents of this folder and the linked copies in `selected/`. The Python command checks each source digest, compiles each file and asks Lean for the axiom dependencies of the named theorems. [Scope](proof/scope.json) lists the expected sources. [Originals](receipts/originals.json) summarizes earlier checks and gives the theorem names for each file.

The records list 537 theorem occurrences, including helpers, and 2,258 constant occurrences across all files. The earlier records report zero explicit imports and empty axiom lists. The Python command covers the named theorems. Counts include repeated names in different modules. Cite a theorem by file, fully qualified name and SHA-256.

## Finite constructions

| Source | Statement and boundary |
| --- | --- |
| [E18](proof/E18.lean#L229) | For every target from 1 through 56, at most five distinct positive divisors of 56 suffice as summands. The target 55 needs five. The proof of `practicalH 56 = 5` is specific to 56. |
| [E834](proof/E834.lean#L52) | A nine-vertex triple system has minimum degree at least seven. It admits a weak three-colouring, fails the weak two-colouring test and passes it after removing each edge or each vertex's incident edges. The witness comes from [Appendix A of arXiv:2512.24850](https://arxiv.org/abs/2512.24850). |
| [E939](proof/E939.lean#L43) | The displayed sums for exponents seven and eight have collective gcd one. Both fail pairwise coprimality. This checks these two lists only. |
| [E1033](proof/E1033.lean#L36) | A 23-vertex counterexample to the proposed triangle degree-sum threshold `3n/2` under `4e > n²`. |
| [Knuth](proof/Knuth.lean#L658) | On the directed binary cube, the arcs cannot be partitioned into three Hamiltonian cycles as defined there. The parameter is `m = 2`. |

The motivating statements include the Formal Conjectures entries for Erdős [18](https://github.com/google-deepmind/formal-conjectures/blob/e59248cf36535a88c7294aab38b7e07d6efa4d07/FormalConjectures/ErdosProblems/18.lean), [834](https://github.com/google-deepmind/formal-conjectures/blob/e59248cf36535a88c7294aab38b7e07d6efa4d07/FormalConjectures/ErdosProblems/834.lean), [939](https://github.com/google-deepmind/formal-conjectures/blob/e59248cf36535a88c7294aab38b7e07d6efa4d07/FormalConjectures/ErdosProblems/939.lean) and [1033](https://github.com/google-deepmind/formal-conjectures/blob/e59248cf36535a88c7294aab38b7e07d6efa4d07/FormalConjectures/ErdosProblems/1033.lean). These files use their own representations.

## Colourings

For [Green's problem 22](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#page=14), the two numbers receiving the same colour are `x + y` and `x · y`. Both must be in the interval. The inputs satisfy `x, y ≥ 3` and may coincide.

| Source | Statement |
| --- | --- |
| [Green22Formal](proof/Green22Formal.lean#L40) | A forcing interval needs endpoint at least 9 for every positive number of colours. One colour suffices at 9. |
| [Green22Two](proof/Green22Two.lean#L210) | The exact thresholds for one and two colours are 9 and 54. |
| [Green22Three](proof/Green22Three.lean#L214) | A three-colouring avoids a match through 773, so any forcing threshold is at least 774. |

For [Green's problem 14](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#page=9), `W(3, k)` concerns progressions of length three in one colour or length `k` in the other. The mixed files give explicit lower bounds. Both sources for `k = 24` give the same bound, `W(3, 24) ≥ 593`.

| Source | Range and result |
| --- | --- |
| [Green14Small](proof/Green14Small.lean#L533) | Exact values 9, 18 and 22 for `k = 3, 4, 5`. Lower bounds 46, 58, 77 and 97 for `k = 7, 8, 9, 10`. The [selected source](../selected/@14-lab-m14/proof/B51.lean) covers `k = 6`. |
| [MixedFirst](proof/MixedFirst.lean) | Lower bounds for `k = 11–20` and `24`. |
| [MixedB](proof/MixedB.lean) | Lower bounds for `k = 21–27`. |
| [MixedC](proof/MixedC.lean) | Lower bounds for `k = 28–33`. |
| [MixedD](proof/MixedD.lean) | Lower bounds for `k = 34–39`. |

## Identities of binary operations

An equation number refers to the displayed identity in the corresponding file. Compare the formula, variable order and multiplication order when consulting the [Equational Theories project](https://github.com/teorth/equational_theories) or its [order-five discussion](https://teorth.github.io/equational_theories/blueprint/order-5-austin-laws.html). Numbering can differ across enumerations.

| Source | Statement |
| --- | --- |
| [Law5206](proof/Law5206.lean#L93) | The law holds exactly when every two elements are equal. No nonemptiness hypothesis is needed. |
| [Law5359](proof/Law5359.lean#L144) | The law is equivalent to idempotence, commutativity and `y · (y · x) = x` together. There is a three-element model and no two-element model. |
| [Law6540](proof/Law6540.lean#L82) | The operation is left projection exactly when the law holds. Equality of the first variables characterizes universal validity of term equations for these operations. |
| [Law7994](proof/Law7994.lean#L409) | For `x = y · (z · ((z · (x · z)) · y))`, the smallest nontrivial finite model has size seven. |
| [Law9435](proof/Law9435.lean#L4479) | For `x = y · ((y · x) · (x · (x · y)))`, the smallest nontrivial finite model has size seven. |
| [Law17260](proof/Law17260.lean#L503) | No models of sizes two through five. A separate [tree construction](proof/Law17260.lean#L775) gives a nontrivial infinite model. These results leave larger finite sizes undecided in this file. See the [separate finite construction](https://github.com/kwv-max/E17260) for context. |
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

Each Lean file retains its original contents and has an adjacent `.lean.license` file. Keep both together. The nine sources carrying an Apache notice use the [Apache License 2.0](LICENSES/Apache-2.0.txt). They are Green14Small, Green22Formal, Knuth, Law26302 and all five Spectrum files. The other seventeen use the academic non-commercial licence identified in their sidecars. Its full text is in the [repository licence directory](../LICENSES/). The [repository licence guide](../LICENSE) describes the editions.

References identify mathematical context and sources of examples. A reference does not confer rights to another publication or imply endorsement. AI assistance was used in preparing this index.

