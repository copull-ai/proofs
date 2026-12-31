# Two neutral marks and the three-mark breakpoint

**A conditional reduction for [constantterm/gln#238](https://github.com/constantterm/gln/issues/238)** · Version 1.0

One or two neutral marks cannot produce strict gain under the rank, height and site laws below. With three pairwise complementary half-rank marks of the same positive degree $d$, the search over prices reduces to one comparison. For each admissible layer $G$,

$$
\boxed{\quad \text{strict gain at some positive price}
\quad\Longleftrightarrow\quad 2h(G)<3d\,r(G).\quad}
$$

The breakpoint is $u_*=3d/2$. Equality fails the strict test. A candidate may have nonzero height and need not be saturated. The result uses the rank, height and site laws in [the proof guide](PROOF_GUIDE.md). It gives a criterion for the marked comparison in the issue. Realizing the data in a specific GLN system is a separate obligation.

## Relation to the discussion

In [the issue discussion](https://github.com/constantterm/gln/issues/238), `@jaradfor` proposed a [relative anchor](https://github.com/constantterm/gln/issues/238#issuecomment-8244314677), and `@manuel-84` described a construction using two Frobenius elements. `@itzikgolo` reported a positive-height construction assuming Theorem D, examined the converse of the Round 3 neutral-mark criterion in `Gap238.lean`, and characterized the nonzero branch on finite nonempty domains, while `@willmcginnis` checked compilation of the 23 modules under standard axioms. `@asystemoffields` subsequently exhibited a bare `W.In S` zero-branch model (`GaussianFoundations.Flat.exists_zero_in`) by modifying the degree theory and place data.

This Lean 4.36.0 proof and ISO C99 checker address the neutral-mark comparison in `ZeroHeightRound3` independently of the elliptic-curve and altered-degree constructions. The Lean file has no explicit imports and the axiom set of each declaration is empty (`[]`). The external arguments are credited here for context. Their proofs are outside the verification record of this package.

## What to check first

Write $M$ for the marked constraint, $n=r(\top)$, $R=r(G)$ and $H=h(G)$. A neutral layer $Y$ has height zero. At price $u$, compare $uR-H$ with the value at **each** $Y\wedge M$. Each site has full rank. On every saturated layer, imposing any nonempty subset of the vanishing conditions increases the height by the layer's rank times the sum of the corresponding degrees. The geometric constraint $G\le M$ is essential for the following search bounds.

* With two marks $X,Y$ of degrees $a\ge b\ge0$, take every affordable step of $\bot,\ X\wedge Y,\ X,\ X\vee Y,\ \top$ at successive unit costs $0,b,a,a+b$. Meet the selected point with $M$ to obtain the greatest maximizing layer. Its saturation is neutral. This includes ties.
* With three marks, first discard any candidate failing $dR\le H$ or $4dR\le2H+dn$. A surviving candidate wins exactly when $2H<3dR$. If $\Delta=3dR-2H>0$, then $\Delta\le\min(h(\operatorname{sat}G),dR,d(n-R))$.
* For a greatest optimizer at the breakpoint, its saturation has nonzero height exactly when a winning candidate exists. If that saturation has a preimage in the specified system and the height comparison laws hold, the same test certifies nonzero extended height there. A measured competitor can give a quantitative lower bound even when the optimizer itself lies off the measurement grid.

The pairwise intersection condition is **also necessary** for the test to work on every admissible layer. If two marks intersect in positive rank, restrict that intersection to $M$. The result satisfies $2H<3dR$ but ties a neutral comparator at every price.

The [finite model](FINITE_MODEL.md) has a single strict winner among 406 admissible layers for one choice of targets. The other five permutations have none. This example attains the upper bound $dn/4$ on the ordinary gain. Repeating one target gives the very same rank and height but only a tie.

## Reproduce the checks

Use Lean 4.36.0 and an ISO C99 compiler providing `uint64_t`. Work in a fresh copy. The Lean file is self-contained and imports no project libraries. The C program has no third-party dependencies.

```sh
sha256sum -c SHA256SUMS
lean --version
lean -o HeightedPlaceMarkThresholdCore.olean proof/HeightedPlaceMarkThresholdCore.lean
cc -std=c99 -O2 -pedantic-errors -Wall -Wextra -Werror \
  c99/heighted_place_mark_cert.c -o mark-cert
./mark-cert
```

The last line should read `All finite checks passed.` See [the verification record](receipts/verification.json) for the exact source digests, the scope of the proof checks and the enumerated counts. Compiling the file checks the Lean terms. The finite calculations exercise the hypotheses and boundary cases separately.

The module has 305 source theorems and 728 constants. The axiom-dependency check includes all 728 constants, with an empty set for each. The independent kernel checked 1,073 declarations in the closure of 467 theorem entries, including the 305 source theorems and 162 projections or other generated entries.

### Try a single numerical candidate

`./mark-cert --test N D R H [Q]` prints one decimal digit. Inputs are unsigned decimal integers of at most 64 bits. The optional $Q$ is a strict lower threshold on **twice** the gain, in the same integer unit as $H$. Its default is zero.

| Command arguments after `--test` | Output | Reason |
| --- | ---: | --- |
| `4 2 2 5` | 1 | Twice the gain is 2. |
| `4 2 2 5 2` | 0 | The requested threshold equals the margin. |
| `4 2 2 6` | 0 | The comparison ties. |
| `4 2 3 7` | 0 | $4DR=24>2H+DN=22$. |
| `4 2 3 8` | 1 | The second bound is tight and the margin is 2. |
| `2 1 1 1` | 1 | The distinct targets in the finite model realize these data. |

The full predicate for an output of 1 is

$$
\begin{gathered}
1\le N,D\le 2^{31}-1,\qquad 0\le R\le N,\qquad 0\le H\le 2^{63}-1,\\
P=DR,\quad Z=DN,\qquad
P\le H,\qquad 4P\le2H+Z,\qquad 2H+Q<3P .
\end{gathered}
$$

A zero digit includes out-of-range data. Malformed or overflowing decimal text gives a usage error. The numerical inequalities alone cannot certify that a layer exists. For normalized rank, a typical choice is $r(G)=R/N$, $d=D$, $h(G)=H/N$ and one height unit $1/N$. More generally `Measurement.Sample` and `UnitScale` specify exactly what is being measured.

## Navigate the Lean file

All names below are in `Marked`. The price argument of `Geometry.Step` is the ordinary $u$. The arguments of `Geometry.bid` and `Geometry.Three.Beats` use the doubled price $t=2u$, so the breakpoint can be tested at $t=3d$ without division.

| Question | Declarations in [the Lean source](proof/HeightedPlaceMarkThresholdCore.lean) |
| --- | --- |
| What assumptions are used? | `Amount`, `Scale`, `Frame`, `Geometry`, `Geometry.Ideal`, `Geometry.Independent`, `Geometry.sites_iff` |
| Why do one and two marks suffice for exclusion? | `Geometry.barrier`, `Geometry.Link.band`, `Geometry.Pair.filtration`, `Geometry.one_mark`, `Geometry.two_marks`, `Geometry.Pair.greatest` |
| Which three-mark test is exact? | `Geometry.Three.pairSum`, `neutral_envelope`, `at_turn_iff`, `single_threshold`, `ordinary_price`, `exact_band`, `four_conditions` |
| Why is each pair condition necessary? | `Geometry.threshold_iff`, `one_fee_obstruction`, `repeated_mark`, `Geometry.Three.same_numbers` |
| What survives projection to numbers? | `least_overlap`, `exact_projection`, `least_base`, `Costs.boundary_unique`, `Geometry.Three.bundle_test`, `sharp_steps` |
| How does a preimage enter? | `HeightMap.gain_iff`, `image_criterion`, `zero_prices`, `lower_bound`, `Measurement.height_test`, `height_certificate` |
| How is the finite example related? | `Sections.geometry`, `Sections.evaluation_sites`, `Sections.Diagram.fourth`, `incidence_iff` |
| What is proved for the executable test? | `Measurement.clears`, `clears_eq`, `all_words`, `cost_test`, `margin_test`, `best_row`, `interval_test`, `existence_test` |

Within each table cell, a short name continues the preceding namespace.

## Attribution and scope

Natsuki Yamaguchi · [Copull](https://copull.ai) · [Proofs](https://github.com/copull-ai/proofs)

The original proof and checker are supplied under the [academic and non-commercial evaluation license](../../LICENSES/LicenseRef-NatsukiYamaguchi-Academic-NC-1.0.txt). It grants no patent or trademark rights. External material is linked for context and remains subject to its own terms.
