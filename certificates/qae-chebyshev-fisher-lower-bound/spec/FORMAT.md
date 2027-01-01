# Mathematical specification and certificate format

Copull · Natsuki Yamaguchi · [Project](https://copull.ai) · [Proofs](https://github.com/copull-ai/proofs)

This document fixes the model, quantifiers and units. The [Lean source](../proof/QaeChebyshevFisherLowerBound.lean) is the specification for algebra, finite sums and words. The real-variable arguments below connect those statements to the statistical experiment. The [C99 reader](../c99/qae_chebyshev_fisher_cert.c) works entirely with integers.

## 1. Observation model

Take $a=\sin\theta$ in the unit interval, $0\le\theta\le\pi/2$. For a depth $n\ge0$ set

$$
d_n=2n+1,\qquad w_n=d_n^2,\qquad c_n=\max(1,n),\qquad p_n=\cos^2(d_n\theta).
$$

A shot has outcomes hit and miss, with conditional probabilities $p_n$ and $1-p_n$. The noise parameter is zero. The squared Chebyshev polynomial $T_{d_n}(a)^2$ is the **miss** probability since $d_n$ is odd. The conventions follow the [model](https://github.com/unitaryfoundation/csAE/blob/7ff70edfc8fb673dcd5f7f833b2ddb84d8b432c2/mlqae/core.py). The [companion bound code](https://github.com/unitaryfoundation/csAE/blob/7ff70edfc8fb673dcd5f7f833b2ddb84d8b432c2/mlqae/zzb_table.py) motivates the comparison. The integer test here has its own rounding rules.

A schedule contains depths $n_i$ and natural multiplicities $s_i$. Its bill and weight at time $t$ are

$$
Q=\sum_{i<t}c_{n_i}s_i,\qquad W=\sum_{i<t}w_{n_i}s_i.
$$

For a conditional plan, a transcript includes the observed bits, all decisions and stopping. The choice at a node uses the past and parameter-independent randomization. The path length is bounded by the query ceiling. Conditioning on a random tape reduces the argument to a deterministic tree. Unpacking a batch of independent shots can only expose more observations. A lower bound valid with the full transcript also holds after retaining just counts or an estimator.

### 1.1. Formal rotation and information

`Qae.Laws` supplies elementary commutative ring laws with zero and one. For $x^2+y^2=1$ the pair $(C_k,S_k)$ starts at $(1,0)$ and is repeatedly multiplied by the rotation with first row $(x,-y)$ and second row $(y,x)$. `Circle.norm` and `Circle.chebyshev` give

$$
C_k^2+S_k^2=1,\quad C_0=1,\quad C_1=x,\quad C_{k+2}+C_k=2xC_{k+1}.
$$

Apply the product rule with input velocity $(-y,x)$. `Circle.tangent` gives velocity $(-kS_k,kC_k)$. For $d=d_n$, $p=C_d^2$ and $\dot p=-2dC_d S_d$, `Circle.fisher_identity` proves

$$
\dot p^{\,2}=4w_n p(1-p).
$$

This polynomial equality includes zero denominators. In the real model take $x=\cos\theta$ and $y=\sin\theta$. Dividing yields angular Fisher information $4w_n$ when $0<p<1$. At an extremum the cleared equality is still valid. The continuous extension of the ratio is $4w_n$. The ordinary score on the observed support at that exact point is zero. The local regularity assumptions below avoid equating these notions.

Write $D=p(1-p)$. `Circle.observe` carries a numerator $A$, a denominator $L$ and a binary history index $z$. The next state is

| Outcome | Numerator | Denominator | Index |
| --- | --- | --- | --- |
| Hit | $DA+(1-p)L\dot p$ | $DL$ | $2z+1$ |
| Miss | $DA-pL\dot p$ | $DL$ | $2z$ |

At known length the index retains leading zeroes implicitly. The weighted mean of the cross terms in the square vanishes. From $(0,1,0)$ and a fixed schedule, $D_*=\prod_{i<t}[p_{n_i}(1-p_{n_i})]^{s_i}$ is common to all leaves. `Circle.fisher_sum` proves $\mathbb E[A^2]=4W D_*^2$. `Circle.accumulated` allows arbitrary starting registers and a quadratic terminal statistic.

For any error $e$ indexed by the final history, let $V=\mathbb E[e^2]$. If $\mathbb E[eA]=D_*v$, then `Circle.cramer_rao` proves the exact identity

$$
\mathbb E[(e_1 A_2-A_1 e_2)^2]=2D_*^2(4WV-v^2)
$$

on two independent copies. Over the reals the left side is nonnegative. At a regular point $A/D_*$ is the likelihood score. For an estimator that does not observe the parameter, $v$ is the angular derivative of its mean. This follows by termwise differentiation of the finite sum and the zero mean of the score.

For a finite adaptive controller `Circle.adaptive_fisher` takes the history, remaining time and a reciprocal for each visited noise factor. A stop contributes no further information. The second moment of the final score equals the initial squared score plus four times the expected future weight. With the same zero-mean argument, any regular locally unbiased estimator therefore satisfies

$$
\mathrm{Var}(\widehat\theta)\ \ge\ \frac{1}{4W_*},\qquad
\mathrm{Var}(\widehat a)\ \ge\ \frac{1-a^2}{4W_*},
$$

where $W_*>0$ bounds the weight on every path. The second inequality uses $da/d\theta=\cos\theta$. For a biased estimator the numerator in the mean square inequality is the squared derivative of its mean. These inequalities concern second moments. Quantiles require a separate argument.

### 1.2. The sharp depth cap and the sharper budget calculation

For $1\le n<m$ the difference $n w_m-m w_n$ factors as $(m-n)(4mn-1)>0$. For depth zero the difference is $w_m-m>0$. Hence a single shot obeys $M w_n\le w_M c_n$ exactly when $n\le M$, for $M\ge1$. `trajectory` sums the nonnegative slacks. It accepts any initial $Q_0,W_0$ with $M W_0\le w_M Q_0$. Equality at time $t$ requires and suffices that the initial slack be zero and every active depth equal $M$. A zero-multiplicity batch places no restriction on its depth.

`cap_iff` says that the bound is uniform over all schedules under a proposed cap $K$ exactly when $K\le M$. `outside` supplies the strict one-shot violation above $M$. At $M=1$, one depth-two shot and one depth-zero shot give $Q=3,W=26$ with $26<27$. `mixed_boundary` rules out testing the physical cap from the total inequality alone.

For a budget block $B=bM+r$ with $0\le r<M$, define $e(0)=0$ and $e(n)=w_n$ for $n>0$. The exact weight maximum with that bill is

$$
W_*(B)=b w_M+e(r).
$$

Here zero denotes an absent residual. An actual depth-zero observation contributes one to both $Q$ and $W$. At cost one, depth one has weight nine. For an upper bound replace depth zero by one. In a partially spent block, add units with zero information to reach the declared bill. Keep any prescribed prefix unchanged and apply the maximum to each separate block.

The same rearrangement gives a **lower** bound on the product of factors $f(w)=\max(0,1-\lambda w)$ for any common $\lambda\ge0$. Merge positive costs whose sum fits. Otherwise transfer from the smaller cost to the larger until one is at the cap. The sum of the two weights increases while their product decreases, with a missing term assigned weight zero. If any earlier factor was clipped, the new largest weight also clips. With all factors positive, expand $1-\lambda(w_1+w_2)+\lambda^2w_1w_2$. This proves the claimed direction. `merge`, `push` and `concentrate` implement it with truncated natural subtraction, using $\lambda=t/D$ and clearing powers of the positive denominator $D$. `shot_extrema` specializes to genuine shots. The C program rounds down along the concentrated multiset only **after** applying the analytic product comparison.

## 2. Which phases are distinguishable?

A period $T$ divides a quantity $z$ when $z=Tk$ for some natural $k$. `translation_iff` gives the equivalence

$$
\left[\forall T>0,z,\quad T\mid dz,\ T\mid ez\ \Longrightarrow\ T\mid z\right]
\quad\Longleftrightarrow\quad \gcd(d,e)=1
$$

for positive degrees $d,e$. `cofactors` constructs $du=ev+1$ with $u\le e,\ v\le d$. This recovers the shift by subtraction of multiples. A common divisor $p>1$ gives the counterexample $T=p,z=1$.

A squared observation allows either sign at each degree. For phases $\pi a/T$ and $\pi(a+g)/T$ with $g>0$ and $2(a+g)\le T$, equality at degree $d$ is equivalent to

$$
T\mid dg\quad\text{or}\quad T\mid d(2a+g).
$$

In this paragraph $a$ is an integer phase numerator. `folded_family_iff` says a set of active degrees separates **all** these pairs precisely when there are no integers $p,q>1$ whose two sets of multiples cover every active degree. The two integers may coincide. For $p\le q$ a covering pair gives the distinct angles

$$
\theta_0=\pi\frac{q-p}{2pq},\qquad \theta_1=\pi\frac{q+p}{2pq}.
$$

Their sum is $\pi/p$ and their difference is $\pi/q$. Conversely the two proper period classes come from the sum and the difference. For real phases this last implication also follows by reducing each nonempty class's sum or difference divided by $\pi$ to lowest terms. Either quantity lies strictly between zero and one. A degree returning it to an integer must be divisible by its denominator. An empty class may use any divisor greater than one.

* For two odd probes, `folded_pair_iff` requires at least one degree one. The pair 3 and 5 gives the explicit collision $\pi/15,4\pi/15$.
* For three degrees all greater than one, `folded_triple_iff` requires and suffices that they be pairwise coprime. The positive-depth support $\{1,2,3\}$ in depth units costs six for one shot each. It attains the minimum possible bill without depth zero, since two distinct positive depths never suffice and three cost at least $1+2+3$.
* If adding a probe to an ambiguous design is allowed, depth zero has cost one and separates the half circle. Every nonempty addition costs at least one. Repeated noisy outcomes can still be statistically hard to distinguish.

The examples require depth zero and two active positive coprime probes. This stronger input convention demonstrates both kinds of check in the same record.

## 3. From binary tests to absolute-error tails

### 3.1. The finite theorem

For any two nonnegative integer mass functions $p_0(x),p_1(x)$ the smallest total error mass of a binary test is $\sum_x\min(p_0(x),p_1(x))$. At each outcome choose the larger mass. Ties give the same cost. `binary_optimum` proves the lower bound and attainability. With two normalized probability laws and equal prior weights, divide the sum by two.

Let $p(x,a)$ now be **joint** mass, already including the prior, on $0\le x<X,0\le a<N$. A transcript may be encoded by a single outcome index $x$. An estimate $e(x)$ is expressed in doubled lattice units. For $0<r\le g$ and at location $a$, either $2a+r\le e(x)$ or $e(x)+r\le2(a+g)$. Hence the minimum of the two masses at $a,a+g$ is bounded by the high error mass at the left endpoint plus the low error mass at the right endpoint.

Sum over locations. Each individual location contributes to each side at most once. Its high and low errors are disjoint because $r>0$. Thus for every finite search limit $k$,

$$
\max_{r\le g<k}\sum_x\sum_{0\le a<N-g}
      \min\{p(x,a),p(x,a+g)\}
\ \le\sum_{x,a}p(x,a)\,\mathbf 1\{|e(x)-2a|\ge r\}.
$$

Empty sums and maxima here are zero. No extra factor of two is needed in this shifted sum. `envelope_iff` identifies the least upper bound over the searched gaps. `valley_monotone` proves monotonicity in both the radius and the search limit. `ziv_zakai` applies this envelope to the actual tail.

The finite example with degree 3 and phases $k\pi/6$ for $k=0,1,2,3$ gives alternating certain hits and misses. On the index lattice its three raw overlap sums are $0,2,0$. Filling valleys gives $2,2,0$, exactly the three minimum tails over all 49 pairs of doubled estimates in $[0,6]$. Here the lattice is the phase index, while the continuous calculation below uses amplitude.

### 3.2. Affinity and the continuous uniform prior

For equal total mass $n$, put $O=\sum_x\min(P_x,Q_x)$ and $F=\sum_x\sqrt{P_xQ_x}$. By Cauchy-Schwarz, applied to the absolute differences and sums of the square roots,

$$
(n-O)^2=\frac14\left(\sum_x|P_x-Q_x|\right)^2\le n^2-F^2.
$$

`affinity` works with integer witnesses $f_x^2\le P_xQ_x$. `overlap_ticks` turns a lower affinity tick $x$ and an upper distance tick $v$ with $xn\le H\sum f_x$ and $H^2\le x^2+v^2$ into $(H-v)n\le HO$. `certified_tail` takes individual witnesses at every inspected pair. For the real, normalized comparisons below use $n=1$ and the same inequality directly.

Let the amplitude be uniform on $[\ell,h]$, write $\Delta>0$ for an amplitude separation, and let $P_a$ denote the full transcript law. Integrate the high error at $a$ and the low error at $a+\Delta$ as in the finite proof. For any estimator,

$$
\Pr\{|\widehat a-a|\ge \Delta/2\}
\ \ge\ \frac{1}{h-\ell}\int_\ell^{h-\Delta}
 \sum_x\min(P_a(x),P_{a+\Delta}(x))\,da .
$$

This also follows by using the estimator to test the two endpoints at their midpoint. Conditioning on private randomization and integrating preserves the inequality. The right side needs no differentiability or unbiasedness of the estimator.

For a Bernoulli shot let $\alpha=\arcsin a$ and $\beta=\arcsin(a+\Delta)$. Its root affinity is

$$
|\cos(d\alpha)\cos(d\beta)|+|\sin(d\alpha)\sin(d\beta)|
\ \ge\ \cos(d(\beta-\alpha))\ \ge\ 1-\tfrac12 d^2(\beta-\alpha)^2.
$$

Also $F\ge0$. If $a+\Delta\le b<1$, the mean value theorem gives $\beta-\alpha\le\Delta/\sqrt{1-b^2}$. These facts give the clipped factors in section 1.2. The pointwise affinity of a tree is the sum of the two child affinities weighted by the square roots of the two branch probability products. It is at least the node affinity times the smaller child bound. Start a stopped node at one. Backward induction gives a lower bound by the minimum product along a feasible path. This holds for the same controller at both parameter values. It includes a policy that stops on some transcripts and continues on others.

For a fixed prefix, take every prescribed factor. For the suffix, use the concentrated multiset separately for each block ceiling. In the numerical files the examples of later decisions do not constrain other legal paths. Only the mandatory prefix, depths and budget ceilings constrain this comparison.

### 3.3. The 432 quantile witnesses

Use $G=10^7$, $H=65536$, $K=128$. The endpoints are integer ticks $L=G\ell,U=Gh$ and $g=G\Delta$. Divide the interval of left endpoints into $K$ equal real cells. In cell $i=1,\ldots,K$ the following integer $b_i$ rounds the largest right endpoint upward.

$$
s=U-L-g,\qquad
b_i=L+g+\left\lceil\frac{i s}{K}\right\rceil,\qquad
D_i=2(G^2-b_i^2).
$$

For each cell start at $x=H$. Process the prescribed and concentrated shots together in nondecreasing depth order, once per shot. Update

$$
x\ \leftarrow\ \left\lfloor \frac{x\max(0,D_i-w_n g^2)}{D_i}\right\rfloor,
\qquad
o_i=H-\left\lceil\sqrt{H^2-x_{\rm final}^2}\right\rceil.
$$

The first rounding loses affinity and the second increases the distance bound. Both are conservative. The cellwise integral bound is the rational number

$$
T(g)=\frac{s\sum_i o_i}{(U-L)KH}.
$$

At percentile $p$ expressed in percent, each row proves $100T(g)>100-p$ and $100T(g+1)\le100-p$. Increasing $g$ decreases the cell length, increases each upper endpoint weakly and increases each penalty. Every rounded product and overlap is therefore nonincreasing. The adjacent failure identifies the last certified tick of **this procedure**. Other tests may certify a larger radius.

With $\varepsilon_p=\inf\{r:\Pr(|\widehat a-a|\le r)\ge p/100\}$, every radius below $g/(2G)$ has insufficient coverage. Thus $\varepsilon_p\ge g/(2G)$. The strict threshold avoids an assumption that the error law has no atoms. The rational values are lower bounds on the exact testing integral and quantile. The integral itself is not evaluated exactly.

### 3.4. Exact two-point examples

For each single-round case compare $\theta_0=\pi/6$ and $\theta_1=\pi/4$. The corresponding amplitudes are $1/2$ and $\sqrt2/2$. Let $z$ count shots with $3\mid d$ and $t$ count the other shots. At the first parameter the $z$ shots are certain misses and the other shots hit with probability $3/4$. At the second parameter all shots are fair. The common support requires all $z$ misses. Its overlap is exactly

$$
O=\sum_{i=0}^t {t\choose i}\min\big(3^i/4^t,\ 2^{-(t+z)}\big).
$$

Use $E=\max(2t,t+z)$. The reader forms the coefficients of $(1+3X)^t$ and $(1+X)^t$ with descending in-place updates. After scaling both to denominator $2^E$, their totals must be $2^E$ and $2^{E-z}$. Sum the smaller coefficients to obtain $2^E O$. The equal-prior absolute-error tail at radius $(\sqrt2-1)/4$ is at least $O/2$. This test is specific to the two-point prior. The uniform-prior calculation uses a full interval of translated pairs.

## 4. Mean square risk allowing bias

The average of the local amplitude benchmark is $\bar w/(4W_*)$ where $w(a)=1-a^2$ and $\bar w=1-(\ell^2+\ell h+h^2)/3$. This is the fraction in `PRIOR`. A single estimator would need pointwise unbiasedness throughout the interval to use that average as an unbiased risk guarantee. In fact, for finite budget the expectation of any bounded estimate is a polynomial in $a^2$. The reason is that $T_{2n+1}(a)$ is odd, each outcome probability is a polynomial in $a^2$, and the transcript tree has bounded degree. Randomization preserves the common degree bound. Such an even polynomial cannot agree with $a$ throughout an interval. This motivates an additional risk inequality.

### 4.1. A weighted integration-by-parts bound

The following real-variable argument uses the information bound of section 1. For a finite budget, possible singular amplitudes in the open interval form a finite set. Almost everywhere the amplitude score $S=\partial_a\log P_a(X)$ satisfies

$$
\mathbb E_a S=0,\qquad \mathbb E_a S^2\le 4W_*/w(a).
$$

Write $\mathbb E$ for the uniform-prior average including the data. A bounded estimator suffices since clipping to the prior interval cannot increase squared error. For any continuous piecewise smooth $f$ that vanishes at both endpoints, integrate $(\widehat a-a)\partial_a(fP_a(x))$ and sum over transcripts. The endpoint term vanishes and the derivative of the error at fixed $x$ is $-1$. Thus

$$
\mathbb E[(\widehat a-a)(f S+f')]=\mathbb E f .
$$

This derivation uses the polynomial likelihood and remains valid after averaging over a random tape. Put $f=w\chi$, where $\chi$ is zero at both endpoints. Since $w''=-2$, integration by parts of the cross term gives $\mathbb E[f'^2]=\mathbb E[w^2\chi'^2+2w\chi^2]$. Let $J=4W_*+2$. Expanding the nonnegative expected square of $\widehat a-a-(f S+f')/J$ now gives

$$
\mathbb E[(\widehat a-a)^2]\ \ge\
\frac{\bar w-\mathbb E[w(1-\chi)^2]-\mathbb E[w^2\chi'^2]/J}{J}.
$$

### 4.2. Rational evaluation

Let $D=h-\ell$, $y=(a-\ell)/D$, and $\chi=\min(1,ky,sk(1-y))$ with $k\ge100$. Use $s=2$ on the standard interval and $s=4$ on the wide interval. The left ramp has $w\le1$. The right ramp has $w\le 1-(h-D/100)^2\le s^{-2}$, a checked integer comparison. The two ramps are disjoint. Their integrals give

$$
\mathbb E[(\widehat a-a)^2]\ \ge\
\frac{1}{J}\left[\bar w-(1+s^{-3})\left(\frac{1}{3k}+\frac{k}{JD^2}\right)\right].
$$

Choose the smallest $k\ge100$ with $3k(k+1)\ge JD^2$. This minimizes the loss among these integer widths by comparing consecutive terms. `mean_risk` uses scale $10^9$, floors $\bar w$ at that scale and rounds each of the two losses upward separately. Clamp the numerator to zero if necessary. The reported denominator is $10^9 J$. [risk.tsv](../receipts/risk.tsv) has one line per case and prior, with $k$ and $sk$ in `k_left` and `k_right`. Its last two fields give an exact rational lower bound on mean square amplitude error for **every** estimator satisfying the experimental assumptions. This is a separate calculation from both the local unbiased benchmark and the percentile evidence.

## 5. The scalar, recoverability and time

The only external computation in [the standalone scalar](../c99/qae_chebyshev_fisher_scalar.c) is

```c
uint64_t l_Qae_stamp(uint64_t m, uint64_t q, uint64_t b, uint64_t h,
                     uint64_t c, uint64_t gap, uint64_t i, uint64_t j,
                     uint64_t u, uint64_t v);
```

Let $H=65536$. The unsigned input box is $1\le m\le1000$, $i,j\le m$, $q,b,h,c,u,v<H$, and $\mathrm{gap}<1000H^2$. Within this box the three required relations are

$$
m(b+Hh)+\mathrm{gap}=w_m q,\qquad
mHc\le\mathrm{gap}<mH(c+1),\qquad
d_i u=d_j v+1.
$$

The result is zero if any condition fails and otherwise

$$
q+H(b+H(c+Hu)).
$$

The source tests equality by two strict comparisons and uses only addition, multiplication, comparison and selection. `stamp_code` is proved by `rfl`. The emitted shifts by 1 and 16 implement multiplication by 2 and $H$. There is no division, heap object, shared initialization or runtime call in this entry. The compiler-generated boxed wrapper and module initialization lie outside its dependency cone.

### Recovering more than four fields

For a fixed triple $(m,i,j)$ the four digits are $q,b,c,u$ in little-endian digit order, independent of byte order in memory. Put $z=w_m q-mb$ and $t=mH$. Recover

$$
h=\lfloor z/t\rfloor-c,\qquad
W=b+Hh,\qquad
\mathrm{gap}=tc+(z\bmod t),\qquad
v=(d_i u-1)/d_j.
$$

The valid bin makes the quotient $h+c$. The last division is exact. `decode_iff` proves uniqueness for valid records, `quotient_read` gives the natural divisions and `decode_word` handles every matching machine input with nonzero result. The coefficient equation forces $u>0$, so no valid record is zero. These statements concern a known set of public depths. The scalar cannot detect an omitted observation by itself.

Example 1 at $m=125$ uses $(i,j)=(125,112)$, with $251\cdot26=225\cdot29+1$. The bill is 1,074, the weight is 272,136 and the margin is 33,646,074. The word is `7318367229183026`. Its digits are $(1074,9992,4,26)$. The reconstructed high weight digit is 4 and $v=29$.

### When a word exists

For any time $t$ in a capped schedule with two specified active anchor depths, `issuable_iff` proves that a nonzero record matching the true totals exists exactly when $Q<65536$ and the two degrees are coprime. The cap theorem gives $W\le w_m Q/m<H^2$. The coefficient construction gives bounded witnesses. No independent promise about the size of the weight is needed. `recorded_information` selects the words **before** quantifying over the future ring and unit vector. On an adaptive path the resulting fixed list has a cleared Fisher identity. Information of the full adaptive experiment is treated by `Circle.adaptive_fisher`, without conditioning a joint score on the observed path as though that path had been fixed in advance.

Natural time is unbounded. Empty batches may advance it without spending any queries. The word deadline depends on the bill. Subtracting a known final batch from a genuine account recovers its previous totals. Reordering batches can leave the word unchanged. It cannot reconstruct a chronology or the raw measurement bits.

### Capacities for two different questions

There are ten 64-bit inputs, 8- and 64-bit local temporaries, no state carried between calls, and one 64-bit result. A caller retaining the result uses 64 bits. The [port audit](../receipts/ports.json) matches every externally bound position. The local variables and an optional stored result are separate from the ABI.

For fixed $(m,i,j)$ let $U_{ij}$ count $1\le u<H$ for which $d_i u-1$ is a multiple of $d_j$ and the quotient is below $H$. Every $W$ from zero through $\lfloor w_m q/m\rfloor$ yields one arithmetically valid accounting. Thus the exact number of distinct valid outputs is

$$
N=U_{ij}\sum_{q=0}^{H-1}\left(1+\lfloor w_m q/m\rfloor\right).
$$

This counts all admitted machine records. Many such pairs do not arise from a shot history. With one additional reserved rejection $R=1$, the minimum fixed length is the bit length of $N+R-1$. There are $2^{64}-N-1$ unused codes in the ABI word.

For an attainable subset, start with one shot each at the positive depths $i,j$. Append any number $r$ of depth-zero shots and $s$ of depth-$m$ shots, rejecting total bills above $H-1$. The number of valid continuation classes is

$$
N_{\mathrm{hist}}=\sum_{s=0}^{\lfloor(H-1-i-j)/m\rfloor}(H-i-j-sm).
$$

Indeed $W-Q$ determines $s$ after removing the initial contributions, since $w_m-m>0$, and $Q$ then determines $r$. A query can ask for both totals after any continuation including the empty one. Each pair is reachable and immediately distinguishable. Reading in reverse order gives the same count by commutativity. Each block acts by adding a pair or entering absorbing rejection, and distinct actions already differ on the empty extension. Thus forward, reverse and parallel summaries each require $N_{\mathrm{hist}}+1$ states including rejection for this restricted experiment. This yields a lower bound for any system accepting the full family of histories. The sign of a folded phase is a separate question.

| $m=i$ | $j$ | Valid machine keys | Bits with rejection | Attainable extension pairs | Bits with rejection |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 125 | 112 | 282488771060370 | 49 | 17088502 | 25 |
| 260 | 226 | 282485323392048 | 49 | 8170050 | 23 |
| 540 | 465 | 283472350552292 | 49 | 3888120 | 22 |
| 1000 | 639 | 275148656124672 | 48 | 2073408 | 21 |

[Finite counts](../receipts/state-counts.json) and [object sizes](../receipts/object.json) refer to different resources. The ABI is a convenient four-digit representation. The count proves no speed or code-size optimum.

## 6. Input grammar

Run the certifier with no arguments from the certificate root or pass all four input paths in order of increasing cap. An optional leading `--risk` selects tab-separated risk output and still checks all records. Exit status zero means the entire input passed. Discard any partial output on failure.

The files contain printable ASCII tokens separated by spaces, tabs, line feeds or carriage returns. Each token has 1 through 95 characters. Decimal integers are unsigned and canonical, with no leading zero except the number 0. Line breaks shown here are for readers. The parser counts tokens. Angle brackets below denote fields and square brackets denote repeated groups with counts given by preceding fields.

```text
QAE 1 <M> 18 10000000 65536 128
CASE <id> <tag> <B> <W_upper> <margin> <4W_upper>
BASE <count> <Q> <W> [<depth> <shots>]
BLOCKS <count> [<limit>]
PATH <rounds> <example_W>
ROUND <count> <Q> <W> [<depth> <shots>]
ANCHOR <i> <j> <u> <v>
WORDS <prefix> <example> <extremal>
BINARY <z> <t> <E> <overlap_numerator> <binary_prior_denominator>
PRIOR <name> <L> <U> <mean_num> <mean_den>
TAIL <percent> <g> <tail_num> <tail_den> <g_times_B> <2G>
ENDCASE
END
```

There are 18 complete cases in each file and exactly one final `END`. Every case has a `BASE`, a `BLOCKS` line and two prior groups. The following table specifies the variable middle section.

| ID | Tag | Prefix and blocks | Other fields |
| --- | --- | --- | --- |
| 1, 2 | `fixed-a`, `fixed-b` | One fixed batch, no suffix blocks | One-round path, anchor, words and binary test |
| 3 | `four-round` | One fixed batch and three positive block ceilings | Four rounds including the prefix, anchor and words |
| 4 | `fixed-cost` | One fixed batch and one suffix budget | Full-spend example with one shot per further decision, anchor and words |
| 5 | `variable-cost` | One fixed batch and one suffix ceiling | A full-spend example of the same form. Early stopping is allowed in the bound |
| 6 through 18 | `any` | Empty prefix and one budget ceiling | Proceed directly to the prior groups |

* IDs 3, 4 and 5 have budgets rounded from $5.6M,4.2M,4.8M$. The thirteen remaining multipliers are $2.2,2.6,3.0,3.4,3.8,4.2,4.6,4.8,5.6,6.4,7.0,8.0,9.5$. For a multiplier $t/10$ the bill is $\lfloor(tM+5)/10\rfloor$.
* A batch count gives the number of depth and positive multiplicity pairs. The prefix depths increase strictly. `ROUND` lines occur exactly `rounds - 1` times. The underlying trial order in the suffix can vary. The four-round example uses each block in full. Every worked path spends $B$. The upper weight uses the concentrated blocks. `margin` equals $w_M B-MW_*$.
* The anchor satisfies $i>j>0$, $u<d_j$, $v<d_i$ and $d_i u=d_j v+1$. The prefix includes $0,i,j$. Each of the three reported words must pass the scalar and decode to the separately recomputed quantities. The first two cases have identical prefix, example and extremal totals.
* `BINARY` appears in the first two cases only. Its last two fields are $2^E O$ and $2^{E+1}$. They are multiword decimal integers.
* Prior names are `standard` then `wide` with endpoints $(1000000,9000000)$ and $(100000,9900000)$ in ticks. The reduced fraction in `PRIOR` is $(3G^2-L^2-LU-U^2)/(12G^2 W_*)$. Each prior has three `TAIL` lines in the order 68, 95, 99. Their two unreduced fractions are $T(g)$ and $gB/(2G)$. Section 3 specifies the strict comparisons. The [risk output](../receipts/risk.tsv) has its own normalization given in section 4.

## 7. Arithmetic bounds and checks

* In the scalar box, $w_mq\le262402205535$, $m(b+Hh)+\mathrm{gap}\le8589934590999$, $mH(c+1)\le4294967296000$, and both sides of the coefficient comparison are at most 131135536. The four-digit maximum is $H^4-1=2^{64}-1$. The range lemmas justify each comparison as a natural comparison after the guards.
* The C reader permits up to 128 stored shots per multiset, 96 in the dyadic test and a bill through 10,000. These storage limits concern the explicit prefix, worked and concentrated multisets. A covered controller can have a longer path within the same bill. Depth is checked before evaluating any weight. The concentrated weight is at most 40,050,000 by the depth inequality. The fixed prior factor is reduced before multiplying by this weight.
* In the tail test $1\le g\le10^6$ and the adjacent test uses at most $10^6+1$. The largest possible squared penalty is 4004009008006004001. A clipped factor returns zero before subtraction. Otherwise $x(D_i-w_n g^2)\le13107200000000000000<2^{64}$. All endpoints satisfy $b_i<G$. The scaled tail numerator and denominator times 100 are at most 8220835840000000. Binary search takes the least integer whose square reaches the required distance.
* In the risk table $J\le160200002$, $k\le8000$, $s^3\le64$ and the interval width in percent is at most 98. The largest numerator in either rounded loss is at most $10^9\cdot65\cdot8000\cdot10000=5.2\cdot10^{18}$. Ceiling division uses quotient and a nonzero-remainder test.
* The binary test uses eight little-endian 32-bit limbs and a checked 64-bit carry. $E\le192$, so even $2^{E+1}$ fits with room to spare. Each small coefficient multiplier is at most 9, including conversion of decimal strings. The parser rejects a nonzero final carry. No floating-point approximations enter any test.

[stamp_tests.c](../c99/stamp_tests.c) uses a separate quotient and bit-field specification. [finite_checks.c](../c99/finite_checks.c) compares the rotation with a separate recurrence, checks decision rules, tests budget exchanges and enumerates phase collisions on 285 grids. The grids include $2pq$ for all candidate covering divisors through 29. [negative.txt](negative.txt) gives the one-based line, field, replacement and expected reason for 43 changes to the first file. Four stream errors complete the short rejection suite. In the exhaustive sweep each decimal token is incremented by one and every other token gets a trailing `X`, one change at a time. These are bounded tests. They complement the universal Lean statements and do not verify the C compiler.
