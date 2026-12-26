# Positive sign uncertainty in dimension one

The [spline construction](SPLINE.md) gives
$C_{93}\le 190519/(200000\pi)<0.3032204061$.
Its [Lean file](proof/SignUncertaintySplineRecord.lean#L8133) checks sign inequalities
using an ordered field with sine and cosine laws. The interpretation over
the reals, including Fourier inversion, is given in the accompanying note.

The rest of this page describes the earlier Hermite construction. Its
C checker handles only that example. The spline has a [separate C99 check](SPLINE.md#replaying-the-integer-comparisons-in-c99).

## The Hermite certificate

A combination of 25 Hermite functions gives the upper bound
$C_{93}<0.3194510401$ for [problem 93a](https://github.com/teorth/optimizationproblems/blob/ce3f5bfc89f32f8264a8f468eabc867f92e5a777/constants/93a.md#L5).
[Lean proves the polynomial sign condition](proof/SignUncertaintyHermiteFull.lean#L5623).
The short Fourier argument below connects that condition to the bound.

This example illustrates how to check polynomial signs over an entire
half-line. The [comparison table](https://github.com/teorth/optimizationproblems/blob/ce3f5bfc89f32f8264a8f468eabc867f92e5a777/constants/93a.md#L22-L23)
lists two bounds below the Hermite bound and above the spline bound. [Du](https://github.com/math-optimization-problems/c93a-sign-uncertainty-constant/tree/d1a1e34267c1f5025ba59830923c80dfac7a34c7/upper-bound-lean)
obtained $0.3032264356$. [Coleman's candidate](https://github.com/c1theo/c93a-sign-uncertainty-certificate/tree/9ada5a043a463ed03603172caa1842643ed6d404)
gives $0.3032264037608396357881$ and is marked unrefereed.

## What the proof checks

Use the [physicists' Hermite polynomials](https://dlmf.nist.gov/18.12.E15)
and the [integer coefficients](proof/SignUncertaintyHermiteFull.lean#L3685)
$a_0,\ldots,a_{24}$. Define

$$
P(y)=\sum_{j=0}^{24}a_j H_{4j}(y),\qquad
Q(2^{28}y^2)=2^{28\cdot48}P(y).
$$

The [polynomial identity](proof/SignUncertaintyHermiteFull.lean#L5474)
uses the even-degree recurrence with $q_m(t)=H_{2m}(y)$ and $t=y^2$.
It starts with $q_0=1$, $q_1=4t-2$ and continues by

$$
q_{m+1}=(4t-8m-2)q_m-8m(2m-1)q_{m-1}.
$$

The resulting `poly` represents $Q$ in increasing order of degree. Lean
checks $Q(0)<0$ and $Q(538795188)<0$, then proves $Q(u)\ge 0$ for every
$u\ge 538795616$ in the ordered fields defined in the file.

* On the 183 intervals from $538795616$ to $38694891011$, the proof
  translates $Q$ and checks a Chebyshev expansion on each interval.
  After rescaling to $[-1,1]$, every Chebyshev polynomial has absolute
  value at most one. A constant term dominating the other coefficients
  in absolute sum therefore suffices.
* [The shift identity](proof/SignUncertaintyHermiteFull.lean#L2694) and
  [the coefficient identity](proof/SignUncertaintyHermiteFull.lean#L3043)
  justify the packed integer computations under explicit size bounds.
  The proof checks those bounds for the witness using 1,984-bit digits.
* [The final translation](proof/SignUncertaintyHermiteFull.lean#L5487)
  has nonnegative coefficients in $u-38694891011$. This covers the
  remaining half-line.

## From signs to a Fourier bound

Take $\widehat f(\xi)=\int_{\mathbb R} f(x)e^{-2\pi i x\xi}\thinspace{}dx$.
Write $A(g)$ for the infimum of radii outside which $g$ is nonnegative.
We use $f(x)=e^{-\pi x^2}P(\sqrt{2\pi}\thinspace{}x)$. To see why $\widehat f=f$,
apply the Gaussian integral to the Hermite generating function. For a
complex parameter $z$ the transform in $x$ sends

$$
e^{-\pi x^2+2\sqrt{2\pi}\thinspace{}xz-z^2}
\quad\longmapsto\quad
e^{-\pi \xi^2+2\sqrt{2\pi}\thinspace{}\xi(-iz)-(-iz)^2}.
$$

On compact sets of $z$, a Gaussian times an exponential in $|x|$
dominates the integrand, and a polynomial factor suffices for each
derivative. Comparing coefficients gives the multiplier $(-i)^n$,
which equals one at every degree $4j$. Thus $f$ and $\widehat f$ are
real, even, continuous, integrable and negative at zero. The sign
theorem gives

$$
C_{93}\le A(f)A(\widehat f)\le
\frac{538795616}{2^{29}\pi}<\frac{3194510401}{10^{10}}.
$$

The Gaussian argument and the estimate $\pi>3.14159265358979323846$
are outside Lean. For an integer check of that estimate, let
$S_n(x)=\sum_{j=0}^{n-1}(-1)^j/((2j+1)x^{2j+1})$.
The tangent addition formula gives
$\pi=16\arctan(1/5)-4\arctan(1/239)$.
The alternating sums give

$$
\pi >16S_{16}(5)-4S_5(239)>314159265358979323846/10^{20}.
$$

[Lean checks the rational comparison](proof/SignUncertaintyHermiteFull.lean#L5498)
after substituting this decimal lower bound for $\pi$.

## Scope of the C calculation

The checker reads the four cut lists and their leading words directly
from the Hermite Lean file. It checks the endpoints, contiguity and strict
increase of the cuts. In each row the [word operations](proof/SignUncertaintyHermiteFull.lean#L1249)
check $\sum_{j=1}^{48}(h_j+1)\le h_0$ with overflow rejected before
addition. Lean separately verifies the scale $2^e$ and the coefficient
bounds $c_0\ge h_0 2^e$ and $|c_j|<(h_j+1)2^e$ for $j>0$.
The C calculation stops at the word inequalities.

The generated functions are `envStepWord` and `envOkWord`. The input
reader, loops, overflow checks and macros for unsigned addition and
comparison are handwritten. These parts and the C toolchain are trusted
for this replay. The [source comparison](../../scripts/slice_verbatim.c)
checks the function bodies after replacing their linkage macro.
The C reader expects the literal layout in the pinned file. The
[scope digest](proof/scope.json) and Lean check establish which source
was proved.

## Reproduce the checks

From the repository root, build and run the [C99 checker](SignUncertaintyHermiteFull_kernel.c) with a C99 compiler providing the exact-width integer types.

```sh
work=$(mktemp -d)
d=certificates/sign-uncertainty
cc -std=c99 -pedantic-errors -O2 -Wall -Wextra -Werror -Wconversion -Wsign-conversion \
  "$d/SignUncertaintyHermiteFull_kernel.c" -o "$work/hermite_check"
"$work/hermite_check" "$d/proof/SignUncertaintyHermiteFull.lean"
```

The expected output is

```text
Hermite: 183 intervals, 8967 leading words, minimum slack 509316950884390
```

As a negative control, set the first constant word to zero. The checker should exit with status 1.

```sh
sed 's/nat_lit 3159840699473852523/nat_lit 0/' "$d/proof/SignUncertaintyHermiteFull.lean" > "$work/changed.lean"
"$work/hermite_check" "$work/changed.lean"
```

For the proof and the two generated C functions, use the
[pinned Linux tools](../../README.md#reproduce-the-lean-checks) from the same
shell. The first command checks both modules, including `leanchecker` and
the external replay of the public theorems with `nanoda_bin`. The remaining
commands compare the embedded function definitions with fresh compiler output.

```sh
./scripts/recheck.sh --strict-lexical --elegance "$d"
lean --root="$d/proof" -o "$work/SignUncertaintyHermiteFull.olean" \
  -c "$work/SignUncertaintyHermiteFull.c" "$d/proof/SignUncertaintyHermiteFull.lean"
cc -std=c99 -pedantic-errors -O2 -Wall -Wextra -Werror \
  scripts/slice_verbatim.c -o "$work/slice"
"$work/slice" "$d/SignUncertaintyHermiteFull_kernel.c" "$work/SignUncertaintyHermiteFull.c"
```

The [source record](receipts/originals.json) identifies the original Lean
4.36.0 check of the Hermite file. Its empty axiom list applies to all 1,028 module constants,
including generated declarations. The external check covered 1,389
declarations in the dependency closure of 444 public theorems.

[MIT license](../../LICENSES/MIT.txt)
