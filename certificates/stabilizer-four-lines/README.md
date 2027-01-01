# Four stabilizer lines

Natsuki Yamaguchi · [Copull](https://copull.ai) · [Proofs](https://github.com/copull-ai/proofs)

For a unit vector $f$ of stabilizer rank at most four, on any number
of qubits, the second stabilizer Renyi moment satisfies
$$
          2^{-n}\sum_P |\langle f,Pf\rangle|^4>4^{-5}.
$$
The sum takes one Hermitian Pauli per unsigned label. The
[argument](argument.md) proves the bound for arbitrary complex
coefficients. The corresponding ledger contribution is S48402.
It leaves the general degree-five conjecture open.

## Why the weights change

After the small-code cases, each triple has a common stabilizer hull
of dimension at least 256. At a central state written as the origin,
two other states that overlap it have a known term in their inner
product. Keeping the phase of that term gives a useful bound on the
Schur complement of the shifted Gram matrix. This is the step that
distinguishes a support argument from an entrywise overlap estimate.

One of the three remaining distances from the center is four. Each
other distance contributes a level $t=\min(d-4,4)$, with orthogonality
assigned to level four. Write $i,j$ for these two levels. At the scale
of the argument the three diagonal lower bounds are $161,a_i,a_j$.
The two moduli incident to the first of these rows are at most
$b_i,b_j$. Let $h$ bound the remaining modulus.

| Level | $a_t$ | $b_t$ | Greatest $h$ in the selected row |
|---:|---:|---:|---:|
| 0 | 161 | 34 | 120 |
| 1 | 193 | 46 | 138 |
| 2 | 209 | 62 | 136 |
| 3 | 217 | 87 | 114 |
| 4, other level below 4 | 221 | 101 | 102 |
| 4, other level 4 | 221 | 101 | 91 |

Take weights $(c,s,s)=(20,17,17)$ except at $(4,4)$, where they
are $(9,7,7)$. The last column is the largest integer $h$ for which
$b_t c+h s<a_t s$. The first row needs $(b_i+b_j)s<161c$.
At $(4,4)$ the first weights fail this test. The second weights work
because the support argument gives $h\le89$ there. Elsewhere the
uniform bound $h\le101$ suffices.

## What is formal

[FourLines.lean](proof/FourLines.lean) proves the weighted comparison
argument. For an eigenvalue at most zero, divide the three absolute
coordinates by their respective weights. Taking moduli in the three
eigenvector equations forces the inequalities in
`Spokes.obstructions`. Strict dominance at a largest scaled coordinate
forces every coordinate to vanish. The proof works in any ordered
system with the explicit laws of `Spokes.Scale`. The table includes
both passing endpoints and rejection at the next integer.

The conversion from Pauli geometry to these inequalities, the
eigenvector argument and the final moment comparison are given in
the written proof. The Lean file covers the discrete comparison and
the implementation. It assumes no external mathematical library.

## The scalar interface

`l_Spokes_step(prior, u, v)` returns the smaller of the previous
ceiling and the table value for the row selected by `u` with partner
`v`. The inputs, carry and output are unsigned 64-bit words. The only
intermediate tests are unsigned comparisons. No products or division
are needed by this function. Pass both orders of a pair to include
both leaf rows.

After any finite prefix, a nonnegative integer passes the initial cap
and every processed row exactly when it is at most the retained word.
This includes the empty prefix and every possible word input.
`Spokes.fromHistory` recovers the conclusion for a pair recorded in
both orders anywhere in the stream. `Spokes.certificate` proves that
the support bound survives the two-row extension and rules out any
nonzero obstruction under the stated initial condition.

For the initial ceiling 138 there are six reachable outputs. They are
all distinguished by threshold queries, even without additional rows.
Reversal preserves the minimum. A block acts by taking a minimum with
one of the same six values on reachable states, with 138 acting as the
identity. Each of the three tasks therefore needs six states or three
bits, with zero reserved and two unused codes. This lower bound is for
arbitrary row streams and subsequent queries. It does not assert that
every such stream comes from one physical Gram matrix. An unrestricted
initial word can be asked for before the first step and needs 64 bits.

## Reproduction and scope

Run `make integrity` and `make check`. The second command builds a
standalone C99 checker, recompiles the scalar for the host and compares
the resulting report with [the recorded output](receipts/checks.txt).
The checker uses integer arithmetic throughout. It covers the small
projection thresholds, all 64 graphs, 21,936 strings of Gaussian phases
including the empty strings, all 25 ordered level pairs and the 15
unordered comparison matrices. The determinant check uses the tighter
rounding for each sum of levels. The least determinant is 263,500 and
the least weighted row margin is 15. The general complex phase bound
comes from the triangle inequality in the proof.

The linked check tests 371,108 scalar evaluations against an independent
integer-division implementation. The compiler function body is byte
identical to the Lean 4.36.0 output. The wrapper supplies fixed-width
types, a comparison and a local diagnostic for the unused entry label.
Neither freestanding object has undefined symbols. The x86-64 code was
executed. The AArch64 code was cross-compiled and inspected only.
The CPU timing in [scalar.json](receipts/scalar.json) measures a separate
36 million calls over the six states and six representative inputs.

[Verification](receipts/verify.txt) includes a fresh check of the
initial environment and the file. The axiom ledger is empty for all
88 module constants including generated declarations. A second kernel
checked 491 declarations in the public theorem dependency closure.
[Originals](receipts/originals.json) records the source digest,
scope, checking results and controls.
