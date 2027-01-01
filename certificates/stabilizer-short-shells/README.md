# Short Barnes-Wall vectors and Walsh energy

Let $L_0=\mathbb Z[i]$ and $L_n=\{(a,a+(1+i)c)/\sqrt{2}:a,c\in L_{n-1}\}$.
Every nonzero vector of squared norm below two is a sum of at most
two minimal lattice vectors. At squared norm two, three suffice.
This proves an extent bound with exponent $\log4/\log(3/2)$ on tensor
products of such factors. The exponent is sharp even on the flat
members of this class. The unrestricted polynomial bound on all flat
vectors remains open.

The [written proof](argument.md) gives the induction on qubit count,
including the choice of Clifford frames, the two Walsh arguments and
the application to extent. S-numbers there refer to the
[base ledger](https://github.com/unitaryfoundation/stabrank-research/tree/4c6fb9cb6e69e42a0cb17d8df2bd07414c2c28b7/ledger/cards).
The algebraic certificate below is a companion to that argument.

## Formal scope

[WalshShells.lean](proof/WalshShells.lean) covers the cleared
power-of-two contradiction and the terminal Walsh obstruction.
The lattice reductions and the derivation of the inputs from Pauli
expectations are mathematical arguments outside Lean.

For the open interval, write $h=1/R$ in the uniform-weight case.
With powers of two $R>1,L,D$, the cleared constraints are
$$
 2R^2\le L,\qquad D(2R^2+R)=DL+4LR(R+1).
$$
The first three public results prove that adjacent powers leave no
intermediate power, a successor of a power greater than one cannot
have a power-of-two product with a power of two, and these two
constraints are incompatible for all such $R,L,D$.

At the endpoint the transform consists of layers of sum-difference
gates. The interface `Energy` requires a natural squared magnitude
satisfying the parallelogram identity. For the real integer Walsh
transform it is the ordinary square, since
$(a+b)^2+(a-b)^2=2(a^2+b^2)$. `Layers` requires matching total energies
between stages. If the initial energy equals the number $r>0$ of
signed rows, the final energy after $m$ layers is $2^m r$. Having
$c$ columns of magnitude $r$ costs at least $r^2c$. Thus $rc\le2^m$.
At $m=4$, the machine tests $c\le16$ and $rc\le16$ without
multiplication or division.

The diagonal equations require order 8 or 16. The sum of the
nonnegative integer weights is $3D/8$ and their sum of squares is
$D(D+8)/64$. The second cannot be smaller than the first.
Order eight is impossible and order 16 forces both sums to be six,
so the weights are zero or one. The argument shows how each of the
two tables gives six active indices. The formal endpoint theorem
rejects the six-by-six requirement using the actual comparison step.

| Theorems in namespace `Shell` | Checked result |
| --- | --- |
| `gap`, `successorGap`, `shortObstruction` | Dyadic inequalities and the uniform-weight contradiction. |
| `layer`, `total` | Exact energy for one layer and an arbitrary compatible sequence. |
| `rectangle`, `feasible` | Area bound at all depths and the two tests at depth four. |
| `decode`, `optimal`, `combine` | Exact capacity after one update or an arbitrary history, with block composition. |
| `survives`, `nextBound` | A valid common column count survives a history or a further step. |
| `diagonalSize`, `endpointCap`, `endpoint` | Necessary counts, the machine cap of two and the final contradiction. |

The cap is exact for the stated energy inequalities. It can exceed
the geometric maximum. For instance, three rows permit five columns
under the area test but the actual Walsh matrix only permits four.
The scalar accepts every pair of unsigned 64-bit inputs. For row count
zero the ambient cap is 16. The initial prior is arbitrary.

For the three-row example, the two differences from a fixed row are
independent over the binary field. They impose two independent affine
constraints on the column labels, leaving four. Three unsigned rows
with the zero row included attain four with positive signs.

For prior 16 and unrestricted row counts the reachable values are
$0,1,2,3,4,5,8,16$. Each is obtained in one step and the final output
distinguishes all eight. Reversing the stream leaves the same minimum,
and a block acts by taking the minimum with its own summary. Thus
forward, reverse and parallel block representations each have eight
states. Three bits would suffice with no reserved or unused values.
The emitted interface has two 64-bit inputs and one 64-bit output,
which also accommodates an unrestricted prior on an empty history.

## Reproduction

Run these commands from this directory using Make, `nm` and a C99
compiler providing exact-width integers.

```sh
make integrity
make check
build/linked --report
```

The checker compares two integer Walsh implementations on every weak
composition of three into eight entries and six into sixteen entries.
It exhausts all signed four-row and six-row subsets, counting columns
where every signed contribution agrees. Four rows give a positive
control. Six rows allow at most two such columns. The checker also
uses 6,324 dyadic parameter triples and 12 controls with a deliberately
non-dyadic coordinate count. The latter stress test is bounded, while
the formal arithmetic argument covers every exponent.

In this stress test $R\le2^{12}$ and $D,L\le2^{30}$ in the dyadic
loop. Both sides are below $2^{62}$. For the larger control value
$D=8R^2(R+1)$ the checker first cancels $DL$ and compares $DR$
against $4LR(R+1)$ at $L=2R^2$. Both products are below $2^{53}$.
The Walsh computations have input absolute sum at most six.

The compiler function in [walsh_shells_scalar.c](c99/walsh_shells_scalar.c)
is a verbatim slice of the output from Lean 4.36.0. The handwritten
wrapper supplies the comparison and locally disables the unused-label
diagnostic for the emitted entry label on GCC and Clang. It has no
runtime dependencies. Both supplied objects have zero undefined
symbols. Only the x86-64 version was executed. The linked test compares
68,121 inputs with a separately implemented integer-division oracle.
The AArch64 artifact is cross-compiled. Rebuilding locally uses the
host compiler instead of either supplied object.

To reproduce the function bytes in a fresh directory, use Lean 4.36.0.

```sh
mkdir -p build/lean
cp proof/WalshShells.lean build/lean/Pruned.lean
(cd build/lean && lean -j1 -DElab.async=false -c Pruned.c -o Pruned.olean Pruned.lean)
sed -n '/^LEAN_EXPORT uint64_t l_Shell_step(.*){$/,/^LEAN_EXPORT lean_object\* l_Shell_step___boxed(/{ /^LEAN_EXPORT lean_object\*/!p; }' build/lean/Pruned.c >build/generated.txt
sed -n '/^LEAN_EXPORT uint64_t l_Shell_step(.*){$/,/^#if/{ /^#if/!p; }' c99/walsh_shells_scalar.c | cmp build/generated.txt -
```

[Verification records](receipts/originals.json) distinguish the user
theorems in the retained build and all public theorems including
generated declarations in the fresh verification. The axiom ledger
covers every module constant. A separate external kernel replays the
public theorem closure. See [the scope](proof/scope.json),
[the verdict](receipts/verify.txt) and [the timings](receipts/trace.txt).
The license in [spec/license.json](spec/license.json) grants no patent rights.
