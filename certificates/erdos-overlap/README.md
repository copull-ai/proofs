# An exact 768-cell example for the Erdős minimum overlap problem

The [Erdős minimum overlap problem](https://github.com/teorth/optimizationproblems/blob/ce3f5bfc89f32f8264a8f468eabc867f92e5a777/constants/1b.md)
asks how small the maximum overlap of two complementary functions can
be. A function on 768 equal cells has maximum overlap strictly below
$0.3808713669$. Its exact value begins $0.380871366868762220985971533304\ldots$.
[Smaller upper bounds are listed publicly](https://github.com/teorth/optimizationproblems/blob/ce3f5bfc89f32f8264a8f468eabc867f92e5a777/constants/1b.md#L76).
Lean checks the maximum for this specific function, and an independent
C calculation recomputes every knot.

## The function and its maximum

On $[-1,1)$ take $N=768$ cells of width $\Delta=2/N$. On cell $i$ set
$f=h_i/D$ and $g=1-f$, with $D=2^{130}$ and $h_i$ given in the
[height tree](proof/ErdosOverlapPure.lean#L2315). At the remaining endpoint
choose $f(1)=0$ and $g(1)=1$. Extend both by zero outside $[-1,1]$.
This gives $f+g=1$ throughout the closed interval. Values at single
points do not change the integral.
The [box and mass checks](proof/ErdosOverlapPure.lean#L2400) give
$0\le h_i\le D$ and $2\sum_i h_i=ND$, so $\int f=1$.

Set $R(x)=\int f(t)g(t+x)\thinspace{}dt$. For an integer $s$ let $I_s$ contain the indices $i$ for which both
$i$ and $i+s$ lie between $0$ and $N-1$. Then

$$
R(s\Delta)=\frac{2}{ND^2}\sum_{i\in I_s}
h_i(D-h_{i+s}).
$$

Equivalently, take the convolution of $h_i$ with $b_j=D-h_{N-1-j}$
for $0\le i,j<N$, both sequences extended by zero. Write $c_m$ for
its coefficient at $m$. The sum above is $c_{N-1-s}$. At a fractional
shift $(s+\theta)\Delta$ with $0\le\theta\le1$, each cell overlaps the
two target cells in proportions $1-\theta$ and $\theta$, counting
out-of-range cells as zero. Consequently $R$ is affine between adjacent
knots and its maximum is attained on the grid. There are 1,535 interior
knots and two zero boundary values at $x=\pm 2$.

The maximum integer knot $M$ occurs at $m=698$. This is the signed
index $k=m-(N-1)=-69$ in the source's formula with $h_{i-k}$. In the
convention $g(t+x)$ above, the corresponding argument is $x=+69\Delta$.

```text
M = 270962020149696369520527717619068652539484229840692291407670721938075436393337522
```

The exact maximum is $2M/(ND^2)=(M/6)/2^{266}$.
In particular $C_{1b}\le 2M/(ND^2)<0.3808713669$.
The decimal with an ellipsis above shows the beginning of the expansion.
Use the fraction or the rounded-up value for an upper bound.
[Lean's decimal comparison](proof/ErdosOverlapPure.lean#L2433) is
non-strict. The strict inequality follows by cross-multiplication of the
exact fraction, as checked in [C](overlap_check.c#L246-L256).

## Scope of the proof and the C calculation

The [Lean identity](proof/ErdosOverlapPure.lean#L2383) checks a product
of packed integers. A [least-bound theorem](proof/ErdosOverlapPure.lean#L2437)
characterizes the maximum integer knot. The
[interpolation theorem](proof/ErdosOverlapPure.lean#L2445) bounds every
barycentric combination of adjacent knots over an ordered commutative
ring with $0\le1$. [Attainment](proof/ErdosOverlapPure.lean#L2465) is
proved at the stated index. The passage from integrals to interpolation
is the geometric argument above, outside the formal proof.

The C checker reads all 96 leaves in the [tagged tree representation](proof/ErdosOverlapPure.lean#L1950).
Each leaf carries a 64-bit tag and 32 digits in base $2^{288}$. The reader
checks the tags and discards them. It verifies the mirrored complement,
unit mass, the 1,535 convolution values and the final zero padding digit.
It checks that only knot 698 attains the stated maximum, then verifies
the reduced ratio and the rounded-up decimal by integer products.

The C implementation uses direct convolution. Each height has at most
131 bits and each knot is below $2^{270}$. Ten 32-bit limbs also suffice
for the decimal comparison. The generated `knotStepWord` evaluates
a multiply-add with carry. With $B=2^{32}$, an update is at most
$(B-1)^2+2(B-1)=B^2-1$. The generated `knotInsideWord` compares the
highest differing limbs with its cross argument set to zero.
Both uses fit in unsigned 64-bit arithmetic.

The reader, convolution loops, multiword arithmetic and unsigned primitive
macros are handwritten. They and the C toolchain are trusted for this
replay. The [source comparison](../../scripts/slice_verbatim.c) checks
the two function bodies after replacing their linkage macro. The
reader expects the literal layout of this file. The [scope digest](proof/scope.json)
and Lean check establish which source was proved.

## Reproduce the checks

From the repository root, build and run the [C99 checker](overlap_check.c) with a C99 compiler providing the exact-width integer types.

```sh
work=$(mktemp -d)
d=certificates/erdos-overlap
cc -std=c99 -pedantic-errors -O2 -Wall -Wextra -Werror -Wconversion -Wsign-conversion \
  "$d/overlap_check.c" -o "$work/overlap_check"
"$work/overlap_check" "$d/proof/ErdosOverlapPure.lean"
```

The expected output is

```text
Overlap: 768 cells, unit mass, 1535 knots, unique maximum at 698, ratio < 0.3808713669
```

As a negative control, change the stated index of the maximum. The checker should exit with status 1.

```sh
sed 's/def peakAt : Nat := 698/def peakAt : Nat := 699/' "$d/proof/ErdosOverlapPure.lean" > "$work/changed.lean"
"$work/overlap_check" "$work/changed.lean"
```

For the proof and the two generated C functions, use the
[pinned Linux tools](../../README.md#reproduce-the-lean-checks) from the same
shell. The first command checks the module, including `leanchecker` and
the external replay of the public theorems with `nanoda_bin`. The remaining
commands compare the embedded function definitions with fresh compiler output.

```sh
./scripts/recheck.sh --strict-lexical --elegance "$d"
lean --root="$d/proof" -o "$work/ErdosOverlapPure.olean" \
  -c "$work/ErdosOverlapPure.c" "$d/proof/ErdosOverlapPure.lean"
cc -std=c99 -pedantic-errors -O2 -Wall -Wextra -Werror \
  scripts/slice_verbatim.c -o "$work/slice"
"$work/slice" "$d/overlap_check.c" "$work/ErdosOverlapPure.c"
```

The [source record](receipts/originals.json) identifies the original Lean
4.36.0 check. Its empty axiom list applies to all 495 module constants,
including generated declarations. The external check covered 966
declarations in the dependency closure of 243 public theorems.

[MIT license](../../LICENSES/MIT.txt)
