# A rational lower bound for the Barnard–Steinerberger autocorrelation constant

For $f\ge 0$ of integral one put $R_f(t)=\int_{\mathbb R} f(x)f(x+t)\thinspace{}dx$.
We give a bounded, continuous, compactly supported $f$ for which
$\min_{0\le t\le 1}R_f(t)>c$, with the following **exact rational** $c$.

```text
c = 0.4103781957225154566209597054434251857438050263112890056497048678810129421334635
D = 0.410378195722515456620959705443425185743805
c − D = 2.63112890056497048678810129421334635 × 10⁻⁴⁴
```

Here $D$ is the published lower bound of [G. Du](https://github.com/teorth/optimizationproblems/pull/1438)
for [problem 1c](https://github.com/teorth/optimizationproblems/blob/ad40c0f897cec38762d6f4980717d9ea52bd9bce/constants/1c.md).
The 79 decimal places specify a lower bound. The optimal value remains
unknown. Earlier one-spike constructions and refinements include
[SeanSagait](https://github.com/teorth/optimizationproblems/pull/354),
[Peter Seelman](https://github.com/teorth/optimizationproblems/pull/1184)
and Du. See also [Barnard and Steinerberger](https://arxiv.org/abs/1903.08731).

**Proof status.** This is a computer-assisted bound with a written
analysis argument. [Lean](proof/BarnardSteinerbergerLBChecked.lean#L2032)
proves nonnegativity of the 52 Chebyshev polynomials returned by a specific
integer program and proves $c>D$. The [independent Bernstein replay](verify_1c_bernstein_and_smoothing.py)
reconstructs the integrals directly at a slightly stronger threshold.
The passage from integrals to polynomials, and from a measure to a continuous
function, is given below. The full real-analysis statement remains outside Lean.

## Reproduce the calculation

From this directory, Python 3.10 or later suffices for the direct check.
All decisions use integers or fractions. Decimal arithmetic is for display.

```sh
python3 -IB verify_1c_bernstein_and_smoothing.py --self-test
```

The script checks the hashes of the [witness](witness.json) and Lean file,
matches the integer literals, integrates 636 nonempty piece overlaps on the
shift intervals, and certifies 71 final subintervals at depth at most two.
The self-test also compares 2,100 small overlaps with a direct antiderivative,
checks 315 translations and tests rejection of negative or inconclusive inputs.

For an additional, coefficient-by-coefficient ISO C99 calculation, run

```sh
work=$(mktemp -d)
cc -std=c99 -pedantic-errors -O2 -Wall -Wextra -Werror acorr_check.c -o "$work/acorr_check"
"$work/acorr_check" witness.json
"$work/acorr_check" witness.json --strengthened
"$work/acorr_check" witness.json --leads > "$work/leads"
python3 -IB verify_1c_bernstein_and_smoothing.py --compare-leads "$work/leads"
```

The [C program](acorr_check.c) accepts the fixed key order and dimensions
of this witness. It uses signed multiword integers, 32-bit limbs and 64-bit
products. It groups the 171 pairs of distinct knots by difference, builds
Chebyshev coefficients from polynomial jumps and checks dominance of the
constant term. Both runs check 52 lists. The first runs at $c$, the second
at $q=c+10^{-80}$. The comparison checks the exponents and all 2,706
leading words at $c$ against Lean's literal table. The C program uses
neither floating point nor Lean's packed arithmetic.

For the Lean part, run the following from the **repository root** with
the [pinned Linux tools](../../README.md#reproduce-the-lean-checks).

```sh
./scripts/recheck.sh --strict-lexical --elegance certificates/autocorrelation
```

## The witness

Let $B=2^{158}$ and $t_0=\text{T0}/B$. Each pair $(i,j)$ in `lat`
specifies a knot $s=i t_0+j$. There are 19 knots from $t_0$ to $1$.
On $[s_i,s_{i+1})$ use the coefficients in row $i$ of `pieces` to set

$$
b_0(x)=2^{-320}\sum_{k=0}^{32}p_{i,k}(x-s_i)^k.
$$

Put $b_0=0$ elsewhere and $a_0=\text{A}/2^{320}$. With the **computed**
mass $m=a_0+\int b_0>0$, set $a=a_0/m$, $b=b_0/m$ and
$\mu=a\delta_0+b(x)\thinspace{}dx$. The atom is an intermediate measure. The
function used for the bound is defined in the next section.

Put $\varepsilon=10^{-80}$ and $q=c+\varepsilon$. The finite checks
establish $b\ge 0$ and, for almost every $0<t<1$,

$$
\Phi(t)=a\thinspace{}b(t)+\int_{\mathbb R}b(x)b(x+t)\thinspace{}dx \ \ge q.
$$

## Smoothing and the endpoints

Write $\widetilde\mu(E)=\mu(-E)$. For $\nu=\widetilde\mu \ast \mu$, the
density on the positive half-line is $\Phi$ and on the negative half-line
its reflection. The atom $a^2\delta_0$ is nonnegative. Values of a density
at finitely many knots have no effect on the measure inequality

$$
\nu\ \ge\ q\thinspace{}\mathbf 1_{[-1,1]}(u)\thinspace{}du.
$$

For $h>0$ let $U_h=h^{-1}\mathbf 1_{[0,h]}$ be a rectangular probability
density. A single $U_\varepsilon$ gives a bounded integrable example,
but its convolution with the atom has jumps. To obtain continuity with
the same support width, take **two half-width boxes** and set

$$
\rho=U_{\varepsilon/2} \ast U_{\varepsilon/2},\qquad
g=\mu \ast \rho,\qquad
\lambda=1-\varepsilon,\qquad f(x)=\lambda g(\lambda x).
$$

The triangular density $\rho$ is bounded, continuous, nonnegative and
supported on $[0,\varepsilon]$. Hence $f$ is bounded, continuous,
nonnegative, compactly supported and has integral one. With
$K=\widetilde\rho \ast \rho$, where $\widetilde\rho(u)=\rho(-u)$, Tonelli's
theorem applied at each fixed $t$ gives

$$
R_g(t)=\int K(t-u)\thinspace{}d\nu(u).
$$

The nonnegative $K$ has integral one and support in
$[-\varepsilon,\varepsilon]$. For $|t|\le\lambda$, the whole support of
$u\mapsto K(t-u)$ lies in $[-1,1]$, so $R_g(t)\ge q$. A change of variable
now gives, **for every** $0\le t\le1$ including both endpoints,

$$
R_f(t)=\lambda R_g(\lambda t)\ge (1-\varepsilon)(c+\varepsilon)
=c+\varepsilon(1-c-\varepsilon)>c>D.
$$

The last strict margin over $c$ is about $5.8962\times10^{-81}$. The
Python replay checks this inequality exactly. The convolution identities
and the use of Tonelli's theorem are mathematical steps in this argument.

## Direct polynomial calculation

Split $[0,1]$ at every knot and every positive difference of knots.
This gives 33 shift intervals. The active pieces and the choices of
integration endpoints are constant in each open interval. Write
$X=Bx$, $H=Bt$, $S_i=Bs_i$, $h_i=S_{i+1}-S_i$,
$T=2^{320}B^{32}$ and $P_i(u)=\sum_k p_{i,k}B^{32-k}u^k$.
Thus $b_0(x)=P_i(X-S_i)/T$ on piece $i$. For a pair of pieces $i\le j$
let $z=H-(S_j-S_i)$. Its bulk contribution before normalization is

$$
\frac{1}{BT^2}\int_{\max(0,-z)}^{\min(h_i,h_j-z)}
P_i(u)P_j(u+z)\thinspace{}du,
$$

interpreted as zero on empty overlaps. The only possible changes are at
$z=-h_i,0,h_j-h_i,h_j$. Fixed endpoints use moments. At a moving endpoint
substitute $v=u+z$ and correct the origin of the antiderivative using

$$
\int_0^z(v-z)^k v^\ell\thinspace{}dv
=(-1)^k\frac{k!\thinspace{}\ell!}{(k+\ell+1)!}\thinspace{}z^{k+\ell+1}.
$$

The degree is at most 65. With $F=65!$ the replay stores the integer
mass $M=FBTm$ and, after adding the atom term, the polynomial
$P=FBT^2m^2\Phi$. Thus the residual to certify is $FBP-qM^2$, with the
denominator of $q$ cleared.

For each of 18 density pieces and 33 correlation intervals, translate to
a local variable and scale to $[0,1]$. For $\sum_{k=0}^n d_k u^k$, its
degree-$n$ Bernstein coefficient at index $j$ is
$\sum_{k=0}^j d_k\binom{j}{k}/\binom{n}{k}$. Nonnegative coefficients
suffice because the Bernstein basis is nonnegative and sums to one.
Subdivide inconclusive cells at the midpoint by de Casteljau's algorithm.
The script fails on a negative endpoint or an unresolved cell at its
depth limit. As a control, the last constant plateau falls below
$D+3\times10^{-44}$ for this witness.

## Exact scope of the Lean proof

[`shape`, `leads_pass` and `certificates_match`](proof/BarnardSteinerbergerLBChecked.lean#L2032)
are closed kernel computations. In particular `matchAll (certsOf wit) leads = true`
is proved by `decide +kernel`. The main theorem
[`autocorrelation_certificates`](proof/BarnardSteinerbergerLBChecked.lean#L2043)
takes no matching assumption. It derives nonnegativity at $z^2\le 1$
for the returned Chebyshev lists over the file's linearly ordered
commutative rings with $0\le1$. The argument uses $|T_k(z)|\le 1$ and
a constant coefficient dominating the sum of the remaining magnitudes.
One correlation cell is split into two certificate tests, giving
$18+33+1=52$. [`bound_exceeds_record`](proof/BarnardSteinerbergerLBChecked.lean#L2049)
compares the two rational numbers by cross multiplication.

The Lean computation uses Kronecker packing with 12,096-bit digits.
The largest coefficient observed in the C check at $c$ uses 12,005 bits.
This observation alone does not establish a carry bound for every
intermediate expression. The general packing and decoding argument,
identification of those polynomials with the overlap integrals, and
smoothing are outside the Lean theorem. The direct calculation above
avoids packing and uses a different polynomial basis at $q$.

[Source record](receipts/originals.json) · [MIT license](../../LICENSES/MIT.txt)
