# A rational lower bound for the Barnard–Steinerberger autocorrelation constant

For a nonnegative continuous probability density $F$ of compact support, put
$R_F(t)=\int_{\mathbb R}F(x)F(x+t)\,dx$. The certificate gives a single $F$
satisfying $R_F(t)\ge(1-\varepsilon)(c+\varepsilon)>c$ for **every**
$t\in[0,1]$, including both endpoints. Here $\varepsilon=10^{-80}$ and
$c$ is the following exact rational number with 79 decimal places.

```text
c = 0.4103781957225154566209597054434251857438050263112890056497048678810129421334635
```

Natsuki Yamaguchi (Copull) · [Problem 1c, entry Yam2026-1c79](https://github.com/teorth/optimizationproblems/blob/11cf7119eac93d6ca01a5cd52a331b3bba815fd6/constants/1c.md) ·
[PR #1547](https://github.com/teorth/optimizationproblems/pull/1547) merged on 27 December 2026.
This is a lower bound. Optimality is open.
See [Barnard and Steinerberger](https://arxiv.org/abs/1903.08731) for the problem.

The [witness](witness.json) has one atom at the origin and 18 polynomial
pieces of degree at most 32. Smoothing yields the continuous density.
The [full Lean theorem](proof/BarnardSteinerbergerComplete.lean#L11946)
uses formal integrals over ordered fields with a compatible comparison.
The [interpretation over the reals](#interpretation-over-the-reals) and
normalization are given below. The [width qualification](#correction-to-the-source-comments-about-the-width)
concerns a separate estimate.

## Reproduce the calculation

From the repository root on Linux with a C99 compiler, Bash and the
[pinned Lean tools](../../README.md#reproduce-the-lean-checks), run

```sh
./scripts/test_acorr.sh
bash certificates/autocorrelation/test_complete.sh
./scripts/recheck.sh --strict-lexical --elegance certificates/autocorrelation
```

For the three integer calculations alone, run the following in this directory.

```sh
work=$(mktemp -d)
for name in acorr_check acorr_complete_check verify_1c_bernstein_and_smoothing; do
    cc -std=c99 -pedantic-errors -O2 -Wall -Wextra -Werror "$name.c" -o "$work/$name" || exit 1
done
"$work/acorr_check" witness.json
"$work/acorr_check" witness.json --strengthened
"$work/acorr_check" witness.json --leads > "$work/leads"
"$work/verify_1c_bernstein_and_smoothing" --self-test --compare-leads "$work/leads" --check-complete
"$work/acorr_complete_check" complete-input.txt
```

* [Bernstein verification](verify_1c_bernstein_and_smoothing.c) checks the source
  digests and the literal tables in both Lean files against the fixed witness.
  It integrates 636 nonempty overlaps and verifies 18 density and 53 correlation
  subintervals at depth at most two. The self-test covers 2,100 small overlaps,
  315 translations, an interior zero and four rejections.
* [Chebyshev verification](acorr_check.c) checks 52 lists at $c$ and again at
  $q=c+10^{-80}$. The comparison at $c$ covers the exponents and all 2,706
  leading words. This program expects the fixed layout of the witness.
* [The complete check](acorr_complete_check.c) verifies 52 lists, 2,706 words,
  171 knot pairs and the final smoothing inequality at $q$. Use the
  [fixed input](complete-input.txt) only. Its first row gives the knot exponent,
  degree, coefficient exponent, four counts and two decimal exponents.
  Its second row is the numerator of $c$. The Bernstein program checks
  the entire input against the second Lean source and the shared data.

These are handwritten checks. They use signed integers with 32-bit limbs and
64-bit products and share some arithmetic routines. Their results rely on the
readers, arithmetic, toolchain and hardware. The Lean proofs are independent
of these programs. [File digests](../../SHA256SUMS) identify the exact inputs.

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
=c+\varepsilon(1-c-\varepsilon)>c.
$$

The last strict margin over $c$ is about $5.8962\times10^{-81}$. The
C99 replay checks this inequality exactly. The convolution identities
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
Bernstein coefficient at index $j$ in degree $n$ is
$\sum_{k=0}^j d_k\binom{j}{k}/\binom{n}{k}$. Nonnegative coefficients
suffice because the Bernstein basis is nonnegative and sums to one.
Subdivide inconclusive cells at the midpoint by de Casteljau's algorithm.
The checker fails on a negative endpoint or an unresolved cell at its
depth limit. As a control, the last constant plateau falls below
$c+10^{-40}$ for this witness.

## Exact scope of the original Lean proof

[`shape`, `leads_pass` and `certificates_match`](proof/BarnardSteinerbergerLBChecked.lean#L2032)
are closed kernel computations. In particular `matchAll (certsOf wit) leads = true`
is proved by `decide +kernel`. The main theorem
[`autocorrelation_certificates`](proof/BarnardSteinerbergerLBChecked.lean#L2043)
takes no matching assumption. It derives nonnegativity at $z^2\le 1$
for the returned Chebyshev lists over the file's linearly ordered
commutative rings with $0\le1$. The argument uses $|T_k(z)|\le 1$ and
a constant coefficient dominating the sum of the remaining magnitudes.
One correlation cell is split into two certificate tests, giving
$18+33+1=52$.

The Lean computation uses Kronecker packing with 12,096-bit digits.
The largest coefficient observed in the C check at $c$ uses 12,005 bits.
This observation alone does not establish a carry bound for every
intermediate expression. The general packing and decoding argument,
identification of those polynomials with the overlap integrals, and
smoothing are outside the original Lean theorem. The direct calculation above
avoids packing and uses a different polynomial basis at $q$.

## A fixed piecewise polynomial at every shift

The [packing theorem](proof/BarnardSteinerbergerComplete.lean#L11893)
identifies the packed computation with a list calculation for this witness.
The [integral theorem](proof/BarnardSteinerbergerComplete.lean#L11899)
works in scaled coordinates, for shifts strictly inside the interval and
away from knot differences. The final theorem includes all excluded shifts.

The second Lean file uses ordered fields with a Boolean comparison agreeing
with the field order. [`barnard_steinerberger_complete`](proof/BarnardSteinerbergerComplete.lean#L11946) uses one fixed
function $h$ for every shift. Here $h$ is the function before mass normalization.
The theorem establishes pointwise nonnegativity,
strict positivity of its formal integral $A$, and the following inequality
for all $0\le t\le 1$, including the two endpoints.

$$
\mathrm{lowNum}\thinspace{}A^2 \le \mathrm{lowDen}\thinspace{}R_h(t),
\qquad \frac{\mathrm{lowNum}}{\mathrm{lowDen}}
=(1-\varepsilon)(c+\varepsilon),\quad \varepsilon=10^{-80}.
$$

Here the integral defining $R_h$ is also a finite sum of antiderivative
values. [`integrand`](proof/BarnardSteinerbergerComplete.lean#L11966) identifies the integrand at each point
as $h(x)h(x+t)$. The theorem [`bound_improves`](proof/BarnardSteinerbergerComplete.lean#L11984) checks the
strict margin over $c$ by cross multiplication. The knots, coefficients and point mass match
[the witness](witness.json). The second file uses $c+\varepsilon$ as
the threshold before smoothing.

### Interpretation over the reals

The following steps are written mathematical arguments. Instantiate the
ordered field with the reals and compare $x$ and $y$ by the Boolean truth
value of $x\le y$. The second file does not construct this real instance.
For a polynomial piece $P(x-a)$ on $[a,b)$ with $a<b$, the integral is
$\sum_j P_j(b-a)^{j+1}/(j+1)$. An empty piece contributes zero. This
identifies the formal integral with the ordinary integral by linearity.
It applies equally to the translated products, whose pieces are taken
on the intersections of the respective intervals.

The theorem [`regular`](proof/BarnardSteinerbergerComplete.lean#L11974) bounds $h$ from above and proves that
it vanishes for negative arguments and from a finite cutoff onward.
It also proves two inequalities equivalent over the reals to
$|h(y)-h(x)|\le L(y-x)$ for $x\le y$. The constant
$L=\mathrm{bsLip}$ is fixed independently of the points.
Thus $h$ is continuous with compact support, and $h(0)=0$ by continuity
from the left.

Now $p=h/A$ is a continuous probability density. Its autocorrelation
is continuous since
$|R_p(t)-R_p(s)|\le (L/A)|t-s|\int_{\mathbb R}p(x)\thinspace{}dx$.
It has a minimum on $[0,1]$, and $R_p=R_h/A^2$ gives the lower bound
for the constant by applying its defining inequality to this $p$.


### Correction to the source comments about the width

The [overview](proof/BarnardSteinerbergerComplete.lean#L10907) and
[local comment](proof/BarnardSteinerbergerComplete.lean#L11986)
overstate the effect of increasing the width by a factor of ten. The theorem
[`wider_tent_falls_short`](proof/BarnardSteinerbergerComplete.lean#L11989) compares lower estimates.
With $q=c+10^{-80}$ held fixed it establishes
$(1-10^{-79})q<c$. A lower estimate below $c$ tells us nothing
about whether the actual autocorrelation falls below $c$. Only that
particular estimate falls short. The proof of the advertised bound uses
the original width and makes no optimality claim.

[Source records](receipts/originals.json) · [MIT license](../../LICENSES/MIT.txt)
