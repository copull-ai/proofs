# A finite example with a strict winner

The abstract upper bound is attainable. We construct a lattice of layers with three unit-degree marks and ambient rank $2$. One arrangement has exactly one winning layer. Repeating one target gives a neutral tie at the same rank and height. The example uses polynomial evaluation over $\mathbb F_2$ and ordinary numerical heights.

[The Lean source](proof/HeightedPlaceMarkThresholdCore.lean) proves the general construction from `Sections`, the seven evaluation-loss conditions, and the sharp incidence criterion. The specific polynomial spaces and their enumeration below are a mathematical example with an independent [C99 check](c99/heighted_place_mark_cert.c). They are not a formal instantiation of GLN.

## The layers

Let $U_k$ be the space of homogeneous polynomials of degree $k$ in $s,t$ over $\mathbb F_2$, of dimension $k+1$. The space of sections is $V=U_3\oplus U_3$. Use a lattice of six generic objects with a bottom, a top and four incomparable lines. Distinct lines meet in the bottom and join to the top.

| Generic object $X$ | Rank $r(X)$ | Available sections $E(X)$ | Dimension |
| --- | ---: | --- | ---: |
| $\bot$ | 0 | $\{0\}$ | 0 |
| $L_1$ | 1 | $(p,0)$ for $p\in U_3$ | 4 |
| $L_2$ | 1 | $(0,p)$ for $p\in U_3$ | 4 |
| $L_3$ | 1 | $(p,p)$ for $p\in U_3$ | 4 |
| $W$ | 1 | $(sf,tf)$ for $f\in U_2$ | 3 |
| $\top$ | 2 | $V$ | 8 |

A layer is $(X,A)$ for a linear subspace $A\le E(X)$. Order both coordinates by inclusion, using the generic lattice in the first coordinate. Different line spaces intersect in zero. For instance $sf=tf$ forces $(s+t)f=0$, hence $f=0$. Thus $E$ preserves meets and is monotone. Meets and joins of layers are computed coordinatewise, using intersection and sum of subspaces in the second coordinate. The generic lattice is a rank-two lattice with four atoms, independent of the number of constant lines over $\mathbb F_2$.

Set
$$
r(X,A)=r(X),\qquad h(X,A)=4r(X)-\dim A,\qquad
\overline{(X,A)}=(X,E(X)).
$$

The dimension formula for sums and intersections gives both modular laws. Nonnegativity follows from the dimension column. Comparable layers of the same rank have identical generic objects. Increasing the section space lowers the height, strictly for a proper inclusion. Thus the assumptions of `Sections.geometry` hold. The saturated moving line has height $1$. All other saturated layers have height $0$.

## Three sites from evaluation

Use $P_1=(1,0)$, $P_2=(0,1)$, $P_3=(1,1)$ and $I_i=(\top,\ker\operatorname{ev}_{P_i})$, where evaluation acts on both cubics. These are full-rank layers. For any subset $S$ of the sites, simultaneous vanishing cuts the dimension of $E(X)$ by $|S|\,r(X)$.

To see this directly, the quadratics $s(s+t),t(s+t),st$ have evaluation columns $(1,0,0),(0,1,0),(0,0,1)$. Multiply each by a linear form equal to one at its own point to get three cubics with the same columns. Evaluation imposes independent conditions on each component of $V$ and on each constant line. On $W$, evaluation is $f(P_i)P_i$, so one scalar condition is imposed at each site. This gives all seven nonempty subset laws required by `Sections.Diagram`.

This example explains why `Independent` is restricted to saturated layers. On $L_1$ take the one-dimensional space spanned by $(s^3+t^3,0)$. Its restrictions at sites 1 and 2 have zero section space. Their join cannot recover the original layer. On the full space $E(L_1)$ the two vanishing conditions have independent evaluations and the two kernels sum to $E(L_1)$.

## The comparison

Choose target $L_i$ at $P_i$, writing the mark as the saturated layer $(L_i,E(L_i))$. Its join with $I_i$ permits exactly the vectors whose value at $P_i$ lies in the target line. The four generic lines give the following best heights after all three restrictions.

* Each constant line is allowed at one point and must vanish at the other two. Its best height is $2$.
* Every section of the moving line has value in the desired target at each point. Its best height is $1$, realized by its entire three-dimensional section space.
* The bottom has height $0$. The constrained top has height $3$ because the three conditions each cost one dimension.

At $u=3/2$, the best neutral value is $0$. The saturated moving line has $R=H=1$ and ordinary gain $1/2=dn/4$. It is the only winner. A proper section subspace raises its height by at least one. With both rank and height divided by $2$, the same witness has rank $1/2$, height $1/2$ and ordinary gain $1/4$. Degrees and prices do not change under this normalization.

At doubled price $t=2u$, the greatest maximizer is the bottom for $t<2$, the moving line for $2\le t<4$, and the constrained top for $t\ge4$. For a permutation of the targets with $f$ fixed positions, the moving line has best height $4-f$. Hence only the identity permutation wins. If the second target is changed to $L_1$ while the first and third stay fixed, the restriction of $L_1$ has rank $1$ and height $1$. It ties its own neutral restriction at every price. This is the obstruction of `Geometry.repeated_mark`.

## How to reproduce the enumeration

Run the [commands in the README](README.md#reproduce-the-checks). The checker enumerates subspaces of $\mathbb F_2^8$ in reduced row echelon form. For a fixed pivot set it fills exactly the free entries to the right of each pivot in nonpivot columns. Each subspace occurs once. The counts in dimensions zero through eight are

$$
1,\ 255,\ 10795,\ 97155,\ 200787,\ 97155,\ 10795,\ 255,\ 1.
$$

There are $417199$ such subspaces. Counting them under every possible generic object gives $417199+3\cdot67+16+1=417417$ layers. For each permutation the checker visits every layer, every subset of sites it satisfies and each integer doubled price from $-2$ to $8$. It checks the upper bound, attainment and inclusion of every tied maximizer in the predicted greatest one.

| Target order | Layers below all three restrictions | Strict winners |
| --- | ---: | ---: |
| 123 | 406 | 1 |
| 132, 213, 321 | 392 each | 0 |
| 231, 312 | 391 each | 0 |

For example, the identity count is $1+3\cdot5+16+374=406$. These summands come from the bottom, three constant lines, moving line and top. The program also checks the best heights at every generic object in all 27 ordered target triples. Eighteen choices have exactly two equal marks and produce the same $(1,1)$ data with a neutral tie. Three have all targets equal.

### Independent smaller checks

* In dimensions 1 through 4 there are respectively $2,5,16,67$ subspaces over $\mathbb F_2$. For one or two marks the checker uses all marks and integer degrees $0\le b\le a\le3$. For three it uses all ordered complementary triples of half-dimensional subspaces and equal degrees 1 through 3. For each integer doubled price from $-2$ through $14$, it computes every neutral score directly and joins the maximizers. There are 6,120 one-mark, 811,580 two-mark and 171,666 three-mark comparisons of the predicted optimum. The polynomial model above additionally tests challengers of positive saturated height.
* The converse check uses **all** ordered half-dimensional triples in dimensions 2 and 4. Of $27+42875=42902$ triples, 3,366 are complementary and 39,536 admit the neutral obstruction.
* The overlap check sets $0\le x\le8$ and $\max(0,x-4)\le p_i\le\min(4,x)$. It counts violations of $2\sum p_i\le3x$ with the pair inequalities imposed. The full count is zero. Removing $p_1+p_2\le x$ gives 16 violations in the 1,125-row box, starting at $(1,1,1,0)$.
* For $P=6,Z=8,H=7$ there are nine nonnegative integer fee tuples satisfying the pair and budget inequalities. None satisfies $2L+3Z\ge6P$. At $H=8$ exactly one tuple satisfies all constraints, namely $(B,\ell_1,\ell_2,\ell_3)=(2,2,2,2)$.
* The checker also compares integer reconstruction across $0\le P\le Z\le128$ and $0\le H\le2Z$, checks closed price intervals, and tests the full Cartesian product of the 18 values in `word_edges` for all five scalar arguments. These bounded calculations supplement the general proofs in [the proof guide](PROOF_GUIDE.md).
