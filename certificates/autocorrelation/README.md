# A rational lower bound for the Barnard–Steinerberger autocorrelation constant

For $f\ge 0$ of integral one put $R_f(t)=\int_{\mathbb R} f(x)f(x+t)\thinspace{}dx$.
We give a bounded, continuous, compactly supported $f$ for which
$\min_{0\le t\le 1}R_f(t)>c$, with the following **exact rational** $c$.

```text
c = 0.4103781957225154566209597054434251857438050263112890056497048678810129421334635
D = 0.410378195722515456620959705443425185743805
c − D = 2.63112890056497048678810129421334635 × 10⁻⁴⁴
```

Here $D$ is the 42-place lower bound stated by [G. Du](https://github.com/teorth/optimizationproblems/pull/1438)
for [problem 1c](https://github.com/teorth/optimizationproblems/blob/ce3f5bfc89f32f8264a8f468eabc867f92e5a777/constants/1c.md).
The difference above compares the two stated thresholds.
[PR #1547](https://github.com/teorth/optimizationproblems/pull/1547)
proposed the 79-place lower bound on 26 December 2026.
The optimal value remains unknown. Earlier one-spike constructions and refinements include
[SeanSagait](https://github.com/teorth/optimizationproblems/pull/354),
[Peter Seelman](https://github.com/teorth/optimizationproblems/pull/1184)
and Du. See also [Barnard and Steinerberger](https://arxiv.org/abs/1903.08731).

**Proof status.** This is a computer-assisted bound with a written
analysis argument. [The original Lean file](proof/BarnardSteinerbergerLBChecked.lean#L2032)
proves nonnegativity of the 52 Chebyshev polynomials returned by a specific
integer program and proves $c>D$. The [independent Bernstein replay](verify_1c_bernstein_and_smoothing.py)
reconstructs the integrals directly at a slightly stronger threshold.
A [second Lean file](#a-fixed-piecewise-polynomial-at-every-shift) constructs the pieces of
one function and proves an autocorrelation inequality for every shift in the
closed interval. The [real interpretation](#interpretation-over-the-reals) identifies
the ordinary integrals, normalizes the mass and justifies taking the
minimum. See the [width correction](#correction-to-the-source-comments-about-the-width)
for a limitation of the comparison in the source comments.

## Reproduce the calculation

From this directory, Python 3.10 or later suffices for the direct check.
All decisions use integers or fractions. Decimal arithmetic is for display.

```sh
python3 -IB verify_1c_bernstein_and_smoothing.py --self-test
```

The script checks the hashes of the [witness](witness.json) and original Lean file,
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

### Replaying the second certificate

The second [C99 checker](acorr_complete_check.c) checks the stronger
threshold $q=c+10^{-80}$, its own set of leading words and the final
scalar comparisons. The following commands still run in this directory.

```sh
python3 -IB verify_1c_bernstein_and_smoothing.py --check-complete
work=$(mktemp -d)
cc -std=c99 -pedantic-errors -O2 -Wall -Wextra -Werror acorr_complete_check.c -o "$work/complete"
"$work/complete" complete-input.txt
```

The expected last line starts with
`ACORR_COMPLETE_ACCEPT lists=52 words=2706 pairs=171`.
The [test script](test_complete.sh) repeats the calculation with undefined
behavior sanitization, checks the output of `-p` and runs four negative
controls. Run `bash test_complete.sh` on Linux with Bash, a C compiler
supporting the sanitizer, Python 3.10+ and standard shell tools.

**Input and scope.** Use only the [fixed input](complete-input.txt) with
this program. It is a single-instance numerical check. Its token reader
assumes the declared dimensions and format. The Python option reconstructs
the entire file and compares it byte for byte before the C test runs.
It checks both Lean source hashes, matches the two sets of witness literals
to `witness.json`, accounts for the changed threshold and reads all 52
exponents and 2,706 words from the
[second table](proof/BarnardSteinerbergerComplete.lean#L11161).

The first line gives the knot exponent, degree, coefficient exponent,
counts of knots, pieces, differences and lists, followed by the decimal
exponents of the width, the target denominator and the previous bound's
denominator. Lines 2 and 3 give the two bound numerators, then `T0`,
`A` and the numerator and denominator of $q$. The next 19, 18 and 32
lines encode `lat`, `pieces` and `deltas` in row order. Each remaining
line gives an exponent, a word count and those words. The first line
and the exponent and count of each table row are in decimal. Other tokens
are hexadecimal integers with a leading minus sign when negative.

For each Chebyshev list the C program checks exact dominance of the
constant coefficient. It separately checks the lower bound on that
coefficient and upper bounds on all other magnitudes supplied by the
leading words. It uses 32-bit limbs and 64-bit products. The optional
`-p` output gives each list's length, constant term and sum of coefficients,
with the latter two values reduced modulo $2^{61}-1$. These residues are
regression checks only. The inequalities use the full integers.

**Trust assumptions.** The two C programs are handwritten reference
implementations. Their numerical results depend on the source, compiler,
standard library and hardware. The comparison with the literal data also
uses Python and its standard library. The C programs share polynomial
arithmetic and use a different representation from Lean. Neither program
is generated from Lean or has its correctness proved by the Lean files.
The second C program checks the numerical premises and the scalar loss
from smoothing. The proof that one function works at every shift is in
the second Lean file. The Lean proofs do not call the C or Python programs.

### Checking both Lean files

Run the following from the **repository root** with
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
Bernstein coefficient at index $j$ in degree $n$ is
$\sum_{k=0}^j d_k\binom{j}{k}/\binom{n}{k}$. Nonnegative coefficients
suffice because the Bernstein basis is nonnegative and sums to one.
Subdivide inconclusive cells at the midpoint by de Casteljau's algorithm.
The script fails on a negative endpoint or an unresolved cell at its
depth limit. As a control, the last constant plateau falls below
$D+3\times10^{-44}$ for this witness.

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
$18+33+1=52$. [`bound_exceeds_record`](proof/BarnardSteinerbergerLBChecked.lean#L2049)
compares the two rational numbers by cross multiplication.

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
The 79-place threshold $c$ is unchanged from the earlier certificate.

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
