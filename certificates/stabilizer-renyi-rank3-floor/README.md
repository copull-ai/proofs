# A fourth-moment floor at stabilizer rank three

Every unit vector $f$ of stabilizer rank at most three satisfies
$\Psi_2(f)\ge1/180>3^{-5}$ in every number of qubits. The
[argument](argument.md) proves the quantum and geometric steps and
obtains the slightly stronger rounding $1/179$. The ledger statement
S48400 uses the conservative $1/180$ bound.

The key case is a pair of lines with squared overlap greater than
$1/32$. Their code has dimension at most 16. Once the full common code
has dimension at least 512, that small code and the third line have
squared overlap at most $1/32$. Their two projection probabilities
then sum to at least $23/28$. This controls cancellation for arbitrary
complex coefficients.

## What the proof checks

[RenyiFloor.lean](proof/RenyiFloor.lean) isolates the ordered algebra
of the estimates. There are no explicit imports. The structure
`Three.Quantities` states the laws used for nonnegative quantities,
including monotonicity of multiplication, reflection of order by squaring,
and cancellation of positive integer scales. Nonnegative real numbers
satisfy these laws. `Three.Observed` is the input from the argument.
It takes the code bound, the cross-term and Cauchy-Schwarz estimates,
the overlap and frame bounds, and the two projected moments as hypotheses.
The Hilbert space, Pauli and stabilizer facts are proved in the written
argument. They are outside the Lean formalization.

In this interface `n` is the exponent $N$ of the common code dimension,
`d` is defined in the argument, and a positive `flag` means $2p\ge1$
in the merged case. Zero means $2p\le1$. Either is valid at equality.
The input to the executable is already classified. It cannot certify
the origin of its inputs.

The public theorem names in [targets.txt](proof/targets.txt) are
relative to the following specification, all in namespace `Three`.

| Interface | Guarantee |
| --- | --- |
| `frameLower`, `transfer` | General frame inequality and fourth-power transfer for a positive cleared scale. |
| `certified` | Every budget passing the selected test proves the corresponding moment bound. |
| `uniform`, `sharpUniform` | Denominators 180 and 179 respectively, for every observation. |
| `threshold`, `allCases` | Necessary and sufficient integral budgets for one test or all four. |
| `decode` | The single-word update implements exactly the selected test and the prior requirement. |
| `optimal`, `bounded` | For every finite history and starting word, the result is the least passing budget. A prior at most 179 stays at most 179. |
| `combine` | Scanning two consecutive blocks equals scanning their concatenation. |
| `recorded`, `appendMoment` | The actual word bounds every valid observation in the history, including a newly appended one. |

The inductive list model is used only in proofs. `Three.single`
identifies one list step with `Three.step` by reflexivity. The latter is
the sole executable scalar. It compares four unsigned 64-bit inputs
and selects a word. The largest branch constant is 179 and there is no
word arithmetic to overflow. Natural exponents in the proof have no
word-size restriction.

## Reproduce the checks

Use a C99 compiler with exact 8-, 32- and 64-bit types, Make, and
`nm`. The shipped binary objects are optional. The check builds a new
object locally.

```sh
make integrity
make check
build/linked --report
```

The standalone checker verifies the four rational tests and all 6,256
ordered triples of squared-overlap labels for $8\le N\le11$. Each
pair contributes zero or $2^{-d}$ for $0\le d\le N$. This includes
unrealizable triples and still covers every realizable configuration.
Four integer superpositions at each size give independent normalization
and parity checks. An integer Walsh transform computes the Pauli and
Bell fourth sums. For each fixed binary shift $a$ the transformed rows
are $\overline{v_j}v_{j\oplus a}$ and $v_jv_{j\oplus a}$. The Pauli
phase drops out after taking the absolute value. The common normalized
denominator is $2^N (\sum_j |v_j|^2)^4$.

The squared norm is checked to be below $2^{13}$. Cauchy-Schwarz bounds
each partial row component by that norm. Parseval and the running
second-sum checks bound each accumulated fourth sum by $2^N$ times
the fourth power of the squared norm, below $2^{63}$. These 16 sample
calculations test the conventions. The continuous bound follows from
the inequalities in the argument.

The linked checker compares 1,064,960 scalar updates with a separate
integer-division implementation. Both GCC and Clang produced identical
integer reports on x86-64. The x86-64 and AArch64 freestanding objects
each have no undefined symbols. AArch64 was cross-compiled only.
The wrapper supplies the unsigned comparison and locally disables the
unused-label diagnostic for the generated entry label on GCC and Clang.
The entire function, including this label, is byte-identical to the
compiler output. Its digest and absolute byte offset are recorded in
[scalar.json](receipts/scalar.json).

To inspect the compiler output with Lean 4.36.0, use a fresh directory.
The module name and single-threaded elaboration match the retained
artifact. The compiler-generated file contains other definitions too.

```sh
mkdir -p build/lean
cp proof/RenyiFloor.lean build/lean/Pruned.lean
(cd build/lean && lean -j1 -DElab.async=false -c Pruned.c -o Pruned.olean Pruned.lean)
sed -n '/^LEAN_EXPORT uint64_t l_Three_step(.*){$/,/^LEAN_EXPORT lean_object\* l_Three_step___boxed(/{ /^LEAN_EXPORT lean_object\*/!p; }' build/lean/Pruned.c >build/generated.txt
sed -n '/^LEAN_EXPORT uint64_t l_Three_step(.*){$/,/^#if/{ /^#if/!p; }' c99/renyi_floor_scalar.c | cmp build/generated.txt -
```

## State and verification scope

Starting from zero with the four possible threshold letters, the five
states are 0, 94, 129, 136 and 179. Each is reachable and the empty
continuation distinguishes any two. The same holds in reverse order.
Each block acts by taking the maximum with its single summary, giving
five distinct maps including the empty block. Thus three bits suffice
and two do not. There are no reserved codes and three unassigned bit
patterns. With an arbitrary prior, even the empty stream may return
any 64-bit value. These counts refer to the abstract stream interface.
They imply no lower bound for a single physical state.

[Originals](receipts/originals.json) records the source digest, the
strict axiom ledger for all 116 constants including generated declarations,
and the fresh replay of the public theorem closure. The retained build
counts 30 user theorems. The fresh verifier counted 52 public theorems
including generated ones. The [verdict](receipts/verify.txt) and
[timings](receipts/trace.txt) are the original outputs.
The [scope](proof/scope.json) traces the paths from the two stream
guarantees to the mathematical and machine statements. The naming and
licensing metadata are in [CITATION.cff](CITATION.cff) and
[spec/license.json](spec/license.json). No patent license is granted.
