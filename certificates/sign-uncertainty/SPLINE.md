# A spline bound for positive sign uncertainty in dimension one

For [problem 93a](https://github.com/teorth/optimizationproblems/blob/ce3f5bfc89f32f8264a8f468eabc867f92e5a777/constants/93a.md#L5),
a spline with 64 pieces on $[0,16]$ gives

$$
C_{93}=A_+(1)^2\le\frac{190519}{200000\pi}<0.3032204061.
$$

The [Lean proof](proof/SignUncertaintySplineRecord.lean#L8133) checks the sign
conditions and the final ten-place comparison in an abstract ordered
field. We give the interpretation over the reals and the Fourier argument
below. The earlier [Hermite example](README.md#the-hermite-certificate)
uses different data and has its own C checker.

## What the theorem says

Put $\lambda=190519/100000$. The [main theorem](proof/SignUncertaintySplineRecord.lean#L8133)
`c93_upper_bound_record` takes an
[ordered field](proof/SignUncertaintySplineRecord.lean#L1641) `F` with a
Boolean comparison agreeing with its total order. A
[`TrigPair`](proof/SignUncertaintySplineRecord.lean#L2567) on `F` supplies
addition formulas, the identity
$\cos^2 t+\sin^2 t=1$, alternating Taylor inequalities, and a number
$h\in[0,2]$ with $\cos h=0$. The cosine inequalities hold at all inputs,
the sine inequalities at nonnegative inputs.

The theorem takes any $r\ge0$ satisfying $4hr^2=\lambda$. Write $G_+$
for the values of `G` on nonnegative arguments and $H$ for `Ghat`.
The five conclusions are

* $G_+(0)+rH(0)<0$.
* $G_+(u)+rH(\lambda u)\ge0$ for every $u\ge1$.
* $H(w)\ge0$ for $16\lambda\le w\le336$.
* $H(w)\ge0$ for every $w\ge336$.
* $10^{10}r^2<3032204061$.

These statements quantify over the indicated field elements. In
particular, the second includes the endpoint $u=1$ and has no upper
cutoff. The structure arguments and the equation for $r$ are hypotheses.
The file does not develop real analysis or construct the Fourier transform
on an $L^1$ space.

For the real interpretation, use the usual order and arithmetic, with
the Boolean truth value of $a\le b$ as the comparison. Take the ordinary
sine and cosine, $h=\pi/2$ and $r=\sqrt{\lambda/(2\pi)}>0$.

The [nested Taylor polynomials](proof/SignUncertaintySplineRecord.lean#L2484)
give $C_j$ and $S_j$ of degrees $2j$ and $2j+1$. For cosine the successive
denominators are $1\cdot2,3\cdot4,\ldots$, and for sine they are
$2\cdot3,4\cdot5,\ldots$ with a leading factor of $x$. Expanding the nests
in $-x^2$ therefore gives the usual factorial denominators. The required
inequalities hold on the entire indicated domains.
Start from $C_0=1\ge\cos x$. Integration
from zero gives $S_0\ge\sin x$ for $x\ge0$. Since
$C_{j+1}(x)=1-\int_0^x S_j(t)\thinspace{}dt$ and
$S_j(x)=\int_0^x C_j(t)\thinspace{}dt$, induction gives upper bounds at
even indices and lower bounds at odd indices. Evenness supplies the
cosine inequalities for negative arguments.

## Reading the spline

Take the 448 signed integers in `coef`, append a zero and divide by
$2^{147}$ to obtain $c_0,\ldots,c_{448}$. The 64 successive lengths
in `gaps` repeat $1,3,3,1$ sixteen times. Starting with $m_0=0$,
take cumulative sums $m_k$, and put $x_k=m_k/8$. For
$x_k\le v\le x_{k+1}$ set $t=(v-x_k)/(x_{k+1}-x_k)$ and use

$$
G_+(v)=\sum_{j=0}^7 c_{7k+j}\binom7j t^j(1-t)^{7-j}.
$$

Adjacent pieces share a control value. The
[selection rule](proof/SignUncertaintySplineRecord.lean#L6602) picks the
first piece whose right endpoint lies strictly above the argument, so
at an interior knot it uses the next piece. Both pieces give the same
value there. At $16$ the last control is zero and the selection rule
returns zero from then on. This gives a continuous $G_+$ on $[0,\infty)$.

Define $G(v)=G_+(|v|)$ on the real line. This continuous even extension
is part of the real argument. Feeding a negative argument directly to
the Lean selection rule would extrapolate the first polynomial.

## From endpoint arithmetic to a cosine integral

For real $w$ the finite formula represents

$$
H(w)=2\int_0^{16}G_+(v)\cos(wv)\thinspace{}dv.
$$

To see the scale, set $y=8v$, $\theta=w/8$, and $S=2^{147}3^7$.
On each interval [`spline_pieces`](proof/SignUncertaintySplineRecord.lean#L7638)
identifies $G_+(y/8)$ with $P(y)/S$ for an integer polynomial of degree at
most seven. The factor $3^7$ clears the powers of the piece lengths
$1$ and $3$ in the $y$ coordinate. The prefactor on the sum of the
integrals in $y$ is $1/(4S)$, accounting for the doubling and $dv=dy/8$.
The [zero-frequency branch](proof/SignUncertaintySplineRecord.lean#L7256)
uses [`isum`](proof/SignUncertaintySplineRecord.lean#L6793), which sums
the endpoint differences of the polynomial primitives. Equivalently,
the integral of each degree-seven Bernstein basis function on $[0,1]$
is $1/8$, so

$$
H(0)=\frac{1}{32}\sum_{k=0}^{63}(m_{k+1}-m_k)
\sum_{j=0}^7 c_{7k+j}.
$$

For $\theta\ne0$, define

$$
A=\theta^6P'-\theta^4P^{(3)}+\theta^2P^{(5)}-P^{(7)},\qquad
B=\theta^7P-\theta^5P''+\theta^3P^{(4)}-\theta P^{(6)}.
$$

The formal derivative identities checked by
[`deriv_fourierCosPrim`](proof/SignUncertaintySplineRecord.lean#L5009)
are $A'+\theta B=\theta^8P$ and $B'=\theta A$.
The usual product rule now gives a primitive of $P(y)\cos(\theta y)$,

$$
\frac{A(y)\cos(\theta y)+B(y)\sin(\theta y)}{\theta^8}.
$$

The fundamental theorem of calculus identifies each endpoint difference
with its integral. Summing these differences gives
[`fsum`](proof/SignUncertaintySplineRecord.lean#L6765).
For $w=0$ the polynomial branch avoids division by zero.

The proof regroups the endpoint differences into 65 terms indexed by
knots. On $1\le u\le16$ it checks the last 60 spline pieces. For
$16\lambda\le w\le336$ it uses 78 interval checks whose coverage extends
to $339$. For $w\ge336$, write $\theta=42+t$ with $t\ge0$. Each of the
eight coefficients in powers of $t$ is a trigonometric polynomial in
$\theta$. The proof bounds these on the entire unit circle by comparing
a scaled polynomial plus its conjugate with a squared modulus and
bounding the error by the sum of absolute coefficients. The phase and
the polynomial variable can then be evaluated together.

## From signs to the squared radius

Use the convention
$\widehat g(\xi)=\int_{\mathbb R}g(x)e^{-2\pi i x\xi}\thinspace{}dx$.
By a change of variables, $g(x)=G(x/r)$ has
$\widehat g(\xi)=rH(2\pi r\xi)$. In particular both functions are
continuous, real and even. The spline has compact support. Integration
by parts on each piece gives $H(w)=O(|w|^{-2})$ at infinity. In the
first integration the internal boundary values cancel by continuity,
the right endpoint is zero, and the sine at the origin vanishes. In the
second integration there are finitely many one-sided derivatives and
the second derivatives on the pieces are integrable. This establishes
the decay even if the slopes jump.

Consequently $g$ and $\widehat g$ are integrable. Pointwise Fourier
inversion gives $\widehat{\widehat g}(x)=g(-x)=g(x)$. The function
$f=g+\widehat g$ is therefore real, even, continuous and integrable,
and $\widehat f=f$. The origin inequality gives
$f(0)=\widehat f(0)<0$, so $f$ is nonzero and both origin conditions
hold strictly. Thus the witness meets the origin conditions in both
the table and the stricter formulation it cites.

For $|x|\ge r$, set $u=|x|/r$. Then $2\pi r|x|=\lambda u$, and

$$
f(x)=G_+(u)+rH(\lambda u)\ge0.
$$

If $A(q)$ denotes the infimum of radii $s>0$ with $q(x)\ge0$ whenever
$|x|\ge s$, both $A(f)$ and $A(\widehat f)$ are at most $r$. Their
product bounds the problem's infimum from above. This reasoning requires
only an admissible radius and gives no claim that $r$ is minimal.

## Rounding and comparison

The [reference table](https://github.com/teorth/optimizationproblems/blob/ce3f5bfc89f32f8264a8f468eabc867f92e5a777/constants/93a.md#L22-L23)
records [Du's bound](https://github.com/math-optimization-problems/c93a-sign-uncertainty-constant/tree/d1a1e34267c1f5025ba59830923c80dfac7a34c7/upper-bound-lean)
of $0.3032264356$ and
[Coleman's unrefereed candidate](https://github.com/c1theo/c93a-sign-uncertainty-certificate/tree/9ada5a043a463ed03603172caa1842643ed6d404)
of $0.3032264037608396357881$. The ten-place upper bound here is
$0.0000059976608396357881$ below the latter.

The [summary table](https://github.com/teorth/optimizationproblems/blob/ce3f5bfc89f32f8264a8f468eabc867f92e5a777/README.md#L153)
rounds Coleman's candidate up to $0.3032264038$. The separate Lean
theorem [`recordMargin_new`](proof/SignUncertaintySplineRecord.lean#L8210)
checks the integer subtraction $3032264038-3032204061=59977$.
At ten decimal places this gives a difference of $59977/10^{10}$.

Interpreting the fraction over the reals gives the sharper outward
rounding $r^2<0.30322040602924807476$. The Lean theorem states the
ten-place inequality. This separate check uses only Python 3.10+
and its standard library. The tangent addition formula gives
$\pi/4=\arctan(1/2)+\arctan(1/3)$, since the sum is in the first
quadrant and has tangent one. The alternating series with an even number
of terms gives a lower bound. Adding the first omitted term gives an
upper bound. Division reverses the order of the positive bounds for $\pi$.

```python
from fractions import Fraction as Q

def interval(n, terms=48):
    lower = sum(Q((-1)**j, (2*j+1)*n**(2*j+1)) for j in range(terms))
    return lower, lower + Q(1, (2*terms+1)*n**(2*terms+1))

a, b = interval(2)
c, d = interval(3)
lo = Q(190519, 800000)/(b+d)
hi = Q(190519, 800000)/(a+c)
previous = Q(55065997109, 10**11)**2
if not (Q("0.30322040602924807475") < lo < hi < Q("0.30322040602924807476")
        < Q("0.3032204061") < previous):
    raise ArithmeticError("radius comparison failed")
print("Both decimal upper bounds hold.")
```

This last calculation checks the radii and rounding only.

## Replay the proof

From the repository root, follow the
[pinned Linux setup](../../README.md#reproduce-the-lean-checks), then run

```sh
./scripts/recheck.sh --strict-lexical --elegance certificates/sign-uncertainty
```

The directory includes both the spline and Hermite modules. The
[scope](proof/scope.json) identifies the source files, and the
[original receipts](receipts/originals.json) give the coverage of the
module-wide axiom checks and the public theorem dependency closures.

## Replaying the integer comparisons in C99

The [C99 checker](verify_93_spline_record.c) is a handwritten implementation
of the spline checks. It contains its own copy of the witness and certificate
data and takes no input file. It uses signed integers represented by arrays
of 32-bit words. Multiplication accumulates a digit product, a previous
digit and a carry, each digit or carry at most $2^{32}-1$. The sum is at
most $(2^{32}-1)^2+2(2^{32}-1)=2^{64}-1$.

The two data arrays hold 122,888 words. They encode the parameters, 64
lengths, 448 spline coefficients, 65 knot entries, eight columns for the
tail, 78 frequency intervals, the enclosures of $\pi/2$ and $r$, and 60
spline intervals starting at $u=1$. The C arithmetic, storage limits,
table reader, tests and compiler are trusted for this replay. The formal
proof uses its own definitions. Neither the C code nor its output is an
assumption of the Lean proof.

From the repository root, use a C99 compiler providing `uint32_t` and
`uint64_t`.

```sh
work=$(mktemp -d)
d=certificates/sign-uncertainty
cc -std=c99 -O2 -pedantic-errors -Wall -Wextra -Werror \
  "$d/verify_93_spline_record.c" -o "$work/check_spline"
"$work/check_spline"
```

The 14 comparisons should all pass, with exit status 0 and the final line

```text
RESULT PASS: V0, V1, V2, V3 hold and r^2 = lambda / (2 pi) < 0.3032204061
```

For a negative control, the command below replaces the numerator of the
ten-place comparison by $3032204060$. The program should report a failed
`R` check, print `RESULT FAIL` and exit with status 1.

```sh
"$work/check_spline" --mutate 6
```

Use decimal arguments `1` through `12` to select a negative control.
Each line reports a single check. Only a run in which every check passes
supports the final result.
Invalid argument syntax gives exit status 2. A failed storage or encoding
check also gives status 2.

## Verification record

The [record for the spline](receipts/originals.json) identifies the source checked
with Lean 4.36.0. The dependency audit found no axiom dependencies
among 1,792 module constants, including generated declarations.
`leanchecker` accepted the module. The separate `nanoda_bin` replay
covered 2,048 declarations in the transitive closure of
861 public theorems. The field, trigonometric laws and radius
equation above are hypotheses of the sign theorem.

[MIT license](../../LICENSES/MIT.txt)
