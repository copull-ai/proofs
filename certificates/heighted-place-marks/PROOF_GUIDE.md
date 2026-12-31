# How the marked comparison reduces to one price

This guide uses the names of [the Lean proof](proof/HeightedPlaceMarkThresholdCore.lean) inside `Marked`. All lattice operations below take place in the **heighted** lattice. Put $n=r(\top)$, write $\bar G$ for saturation, and let $V_u(G)=u\,r(G)-h(G)$. A neutral layer has height zero. The constraint for marks $X_i$ at sites $I_i$ is

$$
A_i=X_i\vee I_i,\qquad M=\bigwedge_i A_i .
$$

A candidate $G\le M$ wins if $V_u(G)>V_u(Y\wedge M)$ for every neutral $Y$. Even when $Y$ is neutral, $Y\wedge M$ can have positive height. Replacing the latter by $Y$ changes the problem.

## The input laws

* `Frame` is a bounded lattice. `Amount` supplies a translation-invariant linear order and associative commutative addition with zero. `Scale` adds additive inverses, an order cut and a commutative distributive product positive on strictly positive factors. The proofs need no division. Statements using an ordinary half-price take $2u=3d$ as a hypothesis.
* In `Geometry`, rank and height are modular valuations. For either $f$, one has $f(S\vee T)+f(S\wedge T)=f(S)+f(T)$. Rank is monotone and vanishes at the bottom. Height is nonnegative and vanishes at both ends.
* Saturation enlarges a layer without changing rank. Comparable layers of equal rank have the same saturation. For $S\le T$ with the same saturation, $h(T)\le h(S)$. Comparable layers of equal rank and equal height coincide. These laws imply that neutral layers are saturated and are closed under meet and join.
* An `Ideal` $I$ of degree $a$ has rank $n$. On **every saturated** $W$ it satisfies $h(W\wedge I)=h(W)+a\,r(W)$. A meet with a full-rank layer preserves rank and saturation.
* `Independent` requires $(W\wedge I)\vee(W\wedge J)=W$ for every saturated $W$. Given the individual ideal laws, this is equivalent to the ideal law of degree $a+b$ for $I\wedge J$ (`ideal_pair_iff`). For three sites, `Sites` asks for the three pairs and for $I_1\wedge I_2$ with $I_3$. Thus the seven nonempty subset laws suffice (`sites_iff`). The stronger hypothesis testing the pair identities on every layer also suffices (`sites_of_separation`).

These laws do not assume that a general maximizer exists. `Step` means a **greatest** maximizer under the constraint. Any theorem that uses a supplied step states which price and which constraint it needs.

## One or two marks

The estimate that handles arbitrary challengers is `idealEstimate`. For $I,G\le N$ with $I$ an ideal of degree $a$,

$$
h(N)+h(\bar G)+a\,r(G)\ \le\ h(G)+h(I).
$$

Indeed $G\vee I\le N$ has full rank. Also $G\wedge I\le\bar G\wedge I$ has the same rank as $\bar G\wedge I$. Apply the height comparisons and add by modularity. If $Z$ is neutral and $h(N)+a\,r(Z)=h(I)$, this gives $V_a(G)\le V_a(Z)$ (`barrier`).

Take two neutral marks $X,Y$ with independent sites of degrees $a\ge b\ge0$. For every neutral $W$ the exact cost is

$$
h(W\wedge M)=a\big(r(W)-r(W\wedge X)\big)+b\big(r(W)-r(W\wedge Y)\big).
$$

For one site, expand $W\vee(X\vee I)=(W\vee X)\vee I$ by modularity and use neutrality of $W\vee X$. Independence makes the two costs add. The four successive links of `Pair.filtration` are as follows.

| End of the link | Charge per additional rank | Neutral layer before restricting to $M$ |
| --- | ---: | --- |
| $X\wedge Y$ | $0$ | $X\wedge Y$ |
| $X\wedge M$ | $b$ | $X$ |
| $(X\vee Y)\wedge M$ | $a$ | $X\vee Y$ |
| $M$ | $a+b$ | $\top$ |

Start at $\bot$. For adjacent layers $S\le T$ at charge $c$, set $e=r(G)-r(G\wedge S)$ for any $G\le T$. The link asserts

$$
0\le e\le r(T)-r(S),\qquad h(G)-h(G\wedge S)\ge c e,\qquad
h(T)-h(S)=c\big(r(T)-r(S)\big).
$$

The first link follows from nonnegativity. For the next three, apply the barrier to $G\vee Z$ and use modularity of $V_c$ to get $V_c(G)\le V_c(G\wedge Z)$. Respectively use $Z=Y,X,X\vee Y$, ambient bounds $Y\vee I_2,X\vee I_1,M$, and ideals $I_2,I_1,I_1\wedge I_2$. In each case $T\wedge Z=S$. The displayed neutral costs give equality on the full link.

These bounds telescope. Each increment contributes at most $(u-c)e$. Take each link of charge at most $u$, including all ties. Charges are nondecreasing, so the resulting layer attains the upper bound. The rank bound on ties, modularity on joining two maximizers, and the equality law for comparable layers give the greatest maximizer (`Pair.greatest`). Its saturation is the indicated neutral layer. This proves exclusion for **all** $G\le M$. Taking the second site to be $\top$ of degree zero gives the one-mark case.

## The exact three-mark test

Assume three neutral marks of rank $n/2$, pairwise intersections of rank zero, equal degree $d>0$, and the site laws above. For neutral $Y$ put $x=r(Y)$ and $p_i=r(Y\wedge X_i)$. For every distinct pair, modularity and monotonicity give $p_i+p_j\le x$. Sum the three bounds and apply the exact neutral cost formula.

$$
2\sum_i p_i\le3x,\qquad
2h(Y\wedge M)=2d\left(3x-\sum_i p_i\right)\ge3dx.
$$

Use doubled price $t=2u$ and doubled score $tR-2H$ for $R=r(G),\ H=h(G)$. The largest neutral score is exactly

$$
E(t)=\max\{0,(t-3d)n\}.
$$

The bottom attains the first value, and $\top\wedge M=M$ attains the second since $2h(M)=3dn$. No optimization over a continuum is needed. With $\Delta=3dR-2H$, the advantage over this envelope is

$$
tR-2H-E(t)=\Delta-\max\{(3d-t)R,(t-3d)(n-R)\}.
$$

Both slopes have the required signs because $0\le R\le n$. The largest advantage is $\Delta$, attained at $t=3d$. In particular equality $\Delta=0$ never wins strictly. To require an advantage greater than $q$ over an interval, it suffices to check both ends (`exact_band`, `closed_band`).

### Exactly why the pair conditions matter

Keep the half-ranks, neutrality, degrees and site laws fixed. The equivalence between a win at some positive price and $\Delta>0$, **for every admissible layer**, holds if and only if all three pair intersections have rank zero (`Geometry.threshold_iff`).

For necessity let $W=X_i\wedge X_j$ have positive rank. It is neutral. The layer $G=W\wedge M$ only pays at the remaining site, so $R=r(W)>0$ and $H\le dR$. This gives $\Delta>0$. Yet $W$ itself supplies a neutral restriction equal to $G$ at every price. Taking $X_1=X_2$ and $X_3$ complementary gives $H=dR$ and $2R=n$. The least overlap tuple $(x,p_1,p_2,p_3)$ violating the summed bound when the first pair condition is dropped is $(1,1,1,0)$. Indeed $p_1+p_2>x$ forces each of $x,p_1,p_2$ to be at least one. The example uses two equal lines and a different line in dimension two. `Three.same_numbers` shows that the same $(R,H)$ as a positive-rank sharp winner can occur in a losing arrangement with one changed mark.

### The optimizer and its image

At $2u=3d$ let $S$ be a greatest maximizer. Then existence of a winner, existence of an admissible $\Delta>0$, $\bar S\ne\top$ and $h(\bar S)>0$ are equivalent (`four_conditions`). If there is no winner, $M$ ties the bottom at zero and is greatest. If there is a winner, the optimizer cannot have neutral saturation because $S=\bar S\wedge M$ (`Step.recover`).

At any other price with a supplied step, its saturation is neutral precisely when its own $\Delta\le0$. When the pivot saturation is neutral, the entire greatest-optimizer schedule is $\bot$ for $2u<3d$ and $M$ for $2u\ge3d$ (`all_prices`). Optimizers are nested as price rises. Their pivot margins increase up to the pivot and decrease after it, allowing weak inequalities and ties. This gives an interval test on ordered measured prices (`Three.interval`, `Measurement.interval_test`).

For the extended height, `HeightMap` takes a specified map `sub` from points, a height `ht`, and a lift which preserves zero, is finite on nonnegative values and preserves and reflects order there. It requires agreement of the two heights on saturated images. If $q_0$ maps to $\bar S$, testing against only neutral images suffices at the pivot (`image_criterion`). The fixed-candidate comparison at all prices also follows when the image represents both endpoints (`image_prices`). None of these statements supplies a preimage.

### What a change of price can buy

Let $S_u,S_v$ be greatest optimizers for the same constraint with $u<v$, and let $G$ be any admissible challenger. Using optimality at $u$ to bound the difference of the two affine functions at $v$ gives

$$
\max\{0,V_v(G)-V_v(S_u)\}
\le V_v(S_v)-V_v(S_u)
\le (v-u)\big(r(S_v)-r(S_u)\big).
$$

Thus any strict improvement at the second price forces rank growth. For a strictly increasing price sequence $u_i$, suppose a quantity $b_i$ stays unchanged at a step or its increment times $u_{i+1}-u_i$ is at most the challenger's improvement at $u_{i+1}$. Then $b_j-b_0\le r(S_{u_j})-r(S_{u_0})$ at every index $j$ (`gain_window`, `Geometry.step_budget`). A measured margin greater than $q$ at index $j$ further implies $d(b_j-b_0+r(S_{u_0}))+q<dn$ in common units (`Measurement.reserve_test`).

## How much height is forced?

For one admissible $G$ set $W=\bar G$, $B=h(W)$, $P=dR$, $Z=dn$, $\ell_i=h(W\wedge A_i)-B$ and $L=\ell_1+\ell_2+\ell_3$. `Three.costs` produces the following inequalities on that same $W$.

$$
B,\ell_i\ge0,\quad B+\ell_i+\ell_j\ge P\ (i\ne j),\quad B+L\le H,\quad
2L+3Z\ge6P .
$$

The pair inequalities apply two-mark exclusion at price $d$. Independence adds the fees and $G\le W\wedge M$ has the same rank as $W\wedge M$. The final bound applies `idealEstimate` to $W\wedge M$ with the degree-$3d$ ideal inside $M$. Consequently

$$
P\le H,\qquad 4P\le2H+Z,\qquad
\Delta\le B,\qquad \Delta\le\min(P,Z-P).
$$

In fact $P+\ell_i\le H$ for every $i$. Summing gives $L\le3(H-P)$ and combining with the last site bound gives the second projected inequality. Adding the three pair inequalities gives $3P\le3B+2L\le B+2H$. On either projected boundary $H=P$ or $4P=2H+Z$, the local costs are unique, with $B=\Delta$ and all $\ell_i=H-P$ (`Costs.boundary_unique`).

The ordinary gain is at most $dn/4$. Equality for an admissible layer is equivalent to $2R=n$, $H=dR$ and $G=\bar G$ (`Three.sharp`). A different necessary condition is useful when place-by-place data are available. Subtract each actual fee $\ell_i$ from $d(R-r(W\wedge X_i))$. Every pair of these savings sums to at least $\Delta$, so strict gain needs positive savings at two or more sites (`two_savings`).

### Projection and exact integer testing

Over natural numbers with $P\le Z$, the two projected inequalities characterize existence of **numerical** local costs (`exact_projection`). For $2H<3P$ use $B=3P-2H$ and $\ell_i=H-P$. Otherwise use $B=0$ and fees $b,P-b,P-b$ with $b=\max(0,2P-H)$. These constructions give the least possible $B$. Geometric realization is a separate question.

For a positive integer scale $D$ with $P=DR,\ Z=DN$, the numerical ceiling for $\Delta$ is $D\lfloor N/2\rfloor$. The row $R=\lfloor N/2\rfloor,\ H=DR$ attains it. `Measurement.Sample` requires an actual layer and an additive order embedding of the integer measurements, including the products. At the pivot, a measured winning row bounds the optimizer's lifted height from below by the lift of the measured $\Delta$ (`height_certificate`).

For `Measurement.clears`, first apply the [range guards](README.md#try-a-single-numerical-candidate) including $H\ge P$. Then $T=2(H-P)$ fits in 64 bits. Strict gain over reserve $Q$ requires $T<P$ and $Q\le P$. Within this branch compare $2P\le T+Z$ and $T+Q<P$. Each sum here is at most $2(2^{31}-1)^2$. `all_words` proves the result for every input word, including failed guards. The C checker compares three independent arithmetic forms and can also check the exported Lean scalar.
