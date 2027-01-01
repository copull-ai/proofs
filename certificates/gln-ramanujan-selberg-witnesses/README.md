<!-- SPDX-License-Identifier: MIT
Copyright (c) 2027 Natsuki Yamaguchi, Copull | https://copull.ai
https://github.com/copull-ai/proofs -->
# Reflections, constant terms and the local factors of Delta

For [constantterm/gln #281](https://github.com/constantterm/gln/issues/281).
The side of a reflection determines whether an odd restriction survives.
The [Lean proof](proof/RamanujanSelbergWitnesses.lean) treats the two sheets,
ordered differential operators, product cells, the first 97 exact coefficients
of $\Delta$, and the scalar update on arbitrary input streams. An independent
[C99 checker](c99/ramanujan_selberg_cert.c) computes 997 coefficients and
[all 168 prime rows](data/delta.tsv).

## Reproduce the checks

Run in this directory with a C99 compiler providing the exact-width integer
types, GNU Make, `nm`, `cmp` and `sha256sum`. All build output goes under
`build/`. The supplied objects are never overwritten.

```sh
make integrity
make check
build/cert --table 31
build/cert --check 97 75013568546
build/cert --constant 1 1
```

The last two commands return `ACCEPT`. A changed sign at 97, a composite
index, `--constant 1 0` and `--constant 2 1` return `REJECT`. Exit codes
are 0 for success, 1 for a false claim, 2 for invalid syntax or a coefficient
index outside 2 through 997, and 3 for a failed internal check or output.
`--constant` takes unsigned 64-bit inputs. `--check` takes a signed
64-bit coefficient. All integers use decimal notation. `make check` builds
the independent checker and a second binary which compares its decisions
with the generated function.

With Lean 4.36.0, reproduce the scalar comparison from the repository
layout in `certificates/`.

```sh
mkdir -p build
lean -j1 -DElab.async=false --root=proof -c build/full.c proof/RamanujanSelbergWitnesses.lean
cc -std=c99 -O2 ../../scripts/slice_verbatim.c -o build/compare
build/compare c99/ramanujan_selberg_scalar.c build/full.c
nm -u c99/ramanujan_selberg_scalar.o
```

The [scalar file](c99/ramanujan_selberg_scalar.c) supplies a small
freestanding header and the verbatim 155-line function. The x86-64 ELF
object has 195 bytes of code. The [Thumb object](c99/armv7em/ramanujan_selberg_scalar.o)
has 224 bytes for Cortex-M4. Both have zero undefined symbols and zero
writable data. Rebuild the latter with `make thumb` and an Arm embedded
GCC toolchain. Object bytes depend on the target and compiler. The checks
used GCC 13.3.0 and Arm GCC 13.2.1 respectively.

## Which reflection acts on the upper half-plane?

Line numbers refer to [Challenge.lean](https://math.mit.edu/~drew/gln/challenge/Challenge.lean)
with SHA-256 `7192667d9446d5714487fb3907e57df3184e74b949f0810ab0477fc7f0b54e1d`.
Write $J=\operatorname{diag}(1,-1)$, $b(g)=[\det g<0]$ and
$\tau z=-\bar z$. For rows $(a,b),(c,d)$ of an invertible real matrix,

$$z(g)=(gJ^{b(g)})\cdot i=\frac{ac+bd+i|ad-bc|}{c^2+d^2}.$$

* Right $J$ reverses the second column. It toggles the sheet and fixes $z$.
* Left $J$ reverses the second row. It toggles the sheet and sends $z$ to $\tau z$.

`HalfPlane.rightJ` and `leftJ` prove these identities in homogeneous
coordinates. `similitude` covers linear actions scaling dot products and
commuting with a quarter turn. Over the reals these include positive
scalings times rotations. Every negative similitude becomes positive after
multiplication by $J$. On the positive component dividing by
$\sqrt{\det g}$ reduces to $\mathrm{SL}_2(\mathbb R)$ with stabilizer
$\mathrm{SO}(2)$ at $i$. This gives the usual quotient by right
$\mathrm{GO}(2)$. In particular, if $z=x+iy$, the representative
$\left(\begin{smallmatrix}y&x\\0&1\end{smallmatrix}\right)$ maps to $z$.

In `CuspFn` (4166–4171), `hn` uses `o.val * o.valᵀ = t • 1`. The
congruence subgroup in `inv` lies in $\mathrm{SL}_2(\mathbb Z)$. For any
given positive-sheet datum $f$ the unique right extension has values
$(f(z), f(z))$. The left translates $\sigma\,\mathrm{uni}(x)$ commute
with right $J$, so their constant terms carry over. Boundedness and
nonvanishing transfer directly. Smoothness transfers on the two open
components. This applies to data satisfying the corresponding hypotheses
of `MaassFn` and `LapFn` (4173, 4235, 4274–4275).

For the adelic comparison use $k=\mathbb Q$ and right invariance under
$K_f=\prod_p\mathrm{GL}_2(\mathbb Z_p)$. The rational left action in
`IsCuspForm` (3947–3955) contains $J$, whose finite part belongs to $K_f$
(3972–3979). Hence $\Phi(Jg,1)=\Phi(Jg,J_f)=\Phi(g,1)$. The same removal
follows from invariance at each finite place and continuity, by density of
finite-support elements in $K_f$. This finite-level hypothesis matters.
`SelbergConj` (4270) itself only asks for `SphericalAt` and the
infinitesimal character in its antecedent. The real-place condition
(4109–4110, 4127, 4249) includes `o.val.det = 1`.

On a fixed scale slice the left extension has values $(f(z),f(\tau z))$.
Thus **both** reflections force an even restriction. With just one imposed,
either parity can occur. `Parity.classical`, `reflected`, `finite_part`,
`both` and `survives` prove this criterion. `forced_zero` covers odd
restrictions when $-v=v$ implies $v=0$. The finite Fourier mode
$(0,1,0,-1)$ on four phases gives an explicit nonzero example. Reflection
conjugates the quarter shift to its inverse. The two sheet-reflection
maps themselves commute. These are parity and transport statements for
given data. Existence of a global Maass eigenform requires analytic input.

## Operators and the constant term

In lines 4003–4014, conjugation by a diagonal $D$ gives $E_{ij}$ weight
$d_i/d_j$. Choosing the opposite convention inverts all weights and gives
the same cancellation. `Differential.adjoint` checks the matrix units.
`System` states the elementary covariance and linearity used from
differentiation. The shift in a column occurs only at a fixed point and
has weight one. Thus the product of the scalar factors in the original
ordered column product is $\prod_j d_{\sigma(j)}/d_j=1$. The proof
permutes only scalars. `capelli_commutes` handles the whole signed sum.
`laplace_commutes` uses $(d_i/d_j)(d_j/d_i)=1$ in line 4231.

In lines 3918–3926 a nonzero product of upper blocks would require the
same intermediate index to be both $\ge i$ and $<i$. `ConstantTerm.blk_mul`
and `unipotent` check the zero product and the inverse actions $I\pm B$.
A proper cut has $i(n-i)$ coordinates. For $V$ cells per coordinate the
sum of $1$ is $V^{i(n-i)}>0$. `rank` gives the exact test for constants
of positive rank and positive natural cell count, and `rejected` takes
two independent choices of count. Rank one has no proper cut, the zero
function violates `ne`, and `single_coset` and `singleton` give the
one-point orbit and the parameter $1$.

For the measure-theoretic application choose a positive finite fundamental
volume $V$ for $\mathbb Q\backslash\mathbb A_{\mathbb Q}$ and product
measure. The classical interval has length $N>0$. The constant integrals
are $V^{i(n-i)}$ and $N^{i(n-i)}$. A single cut $i=1$ suffices for every
$n\ge2$. The Lean cell sum is the discrete product calculation. Passing to
these integrals uses the ordinary Haar volume and product measure facts.

## Local arithmetic and exact widths

For $\Delta=q\prod_{m\ge1}(1-q^m)^{24}$ the coefficient at index $j$
uses degree $k=j-1$ of the product. Lean represents a signed integer by
a difference of two naturals. It applies the factors $q^m-1$ in 24 passes,
so the sign reversals cancel. `Delta.stable` proves independence of
every cutoff $w\ge96$ for $k\le96$. Each lane is bounded by $2^{24}3^k$,
strictly below $2^{179}$. Offsetting by $2^{179}$ in base $2^{180}$ therefore
separates signed digits. `coefficient` links the digit readout modulo
$(2^{180})^{97}$ to the actual product. `actual` checks the packed sample by
definitional equality. `elliptic` proves $\tau(j)^2<4j^{11}$ for **every**
$1\le j\le97$.

For primes, `conjugate_roots` gives distinct roots in real coordinates,
using the stated arithmetic, halving and square-root laws of `Delta.Line`.
Their squared absolute value is $p^{11}$. In the normalization of `Sat`
the unitary roots have elementary symmetric values $\tau(p)/p^{11/2}$
and $1$. The unscaled orbit sums use $\sqrt p$ in degree one, hence give
$\tau(p)/p^5$ and $1$. This tests local polynomials of the holomorphic
weight-twelve form. No global automorphic construction or general
Ramanujan or Selberg bound is inferred.

The C99 checker multiplies by $1-q^m$ in descending degree with checked
signed subtractions, then independently tests

$$(j-1)\tau(j)+24\sum_{k=1}^{j-1}\sigma_1(k)\tau(j-k)=0.$$

The peak absolute intermediate coefficient is 549323261313753071.
Products use two 64-bit limbs from four 32-bit partial products. Both
$p^5$ and $4p^6$ fit one word through 997. Positive and negative sums
are accumulated separately with carry checks. The final comparison is
strict, including at the limb boundary.

## The scalar contract and proof map

`l_Evidence_update(s,tag,a,b,c,d)` takes and returns unsigned 64-bit
words. Each input record is known before that step. Unused payload fields
are ignored.

| Tag | Observation |
|---:|---|
| 0 | No report. |
| 1 | Constant of rank `a` and value `b`. Pass exactly for `a = 1` and `b > 0`. |
| 2 | Pass for $2\le a\le29$, $b<2^{28}$ and $b^2<4a^{11}$. |
| 3 | Pass when the high-first pair `(a,b)` is strictly less than `(c,d)`. |
| Other | Reject. |

The tag-2 limit gives $4\cdot29^{11}=48802039062823316<2^{56}$.
The two-word branch covers 31 through 97 in the certificate and all
primes through 997 in the C check. A raw comparison cannot authenticate
primality or a coefficient. `localRecord` builds the proved operands.
The checker recomputes them before accepting a signed claim.

From any seed the state is clamped at 2, including at time zero. Read 0
for no report, 1 for confirmed evidence, 2 for rejection. The state is the
maximum so far. All three are reachable and immediately distinguishable.
Order reversal preserves the result. A block acts by taking a maximum
with one of the same three values, distinguishable on seed zero. Thus
each reading needs three possibilities, two bits with no reserved code.
The fourth code also reads as rejection. A strict increase erases the
previous value. There is no clock rollover or recovery of the input order.

| Part | Checked statements |
|---|---|
| M1 | `Parity.survives`, `Differential.capelli_commutes`, `ConstantTerm.unipotent` and `Delta.coefficient` |
| M2 | `Parity.both`, `ConstantTerm.rank`, `Evidence.small_order` and `twoWords_exact` |
| M3 | `Evidence.history` and `run` allow every seed, record stream and finite prefix. |
| M4 | `ceiling` characterizes every upper bound on the prefix maximum. `Delta.elliptic` supplies the local inequality. |
| M5 | `scalar` unfolds `update` by reflexivity. `eleven` and `square` justify the guarded arithmetic. |
| M6 | `reading` and `faithful` identify the word output with the mathematical history at every time. |
| M7 | `audit`, `accepted`, `irreversible` and `local_stream` use the history bound and word identities in the same proof. |

[Recorded checks](receipts/originals.json) cover every module constant
including generated declarations, the fresh kernel replay, and external
replay with an empty permitted axiom list. The [source](proof/RamanujanSelbergWitnesses.lean)
uses LicenseRef-NatsukiYamaguchi-Academic-NC-1.0.
The C files, build instructions and documentation use MIT.

Natsuki Yamaguchi · [Copull](https://copull.ai) · [Repository](https://github.com/copull-ai/proofs)
