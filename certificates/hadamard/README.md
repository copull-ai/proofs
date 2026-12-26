# Hadamard matrices of orders 2396 and 2572

These are Lean 4.36.0 proofs of existence for two known orders. Each file
defines a particular matrix, checks a compact representation by kernel
reduction, and derives the Gram identities in an arbitrary commutative
ring. The constructions are due to **Robert Hanson** and **Kishan**.

| Order | Source of the entries | Start of the concrete proof | License of the entire Lean file |
| --- | --- | --- | --- |
| 2396 | [Hanson, *A Hadamard Matrix of Order 2396* (2026)](https://doi.org/10.5281/zenodo.24761030) | [`Hadamard2396.accepted`](proof/Hadamard2396.lean#L2451) | [CC BY 4.0](../../LICENSES/CC-BY-4.0.txt) |
| 2572 | [Kishan, *New Hadamard matrices* (2026)](https://github.com/vatskishan03/Hadamard/tree/d885022144ba6bf4efa8315e14871a3736947527/hadamard/2572) | [`Hadamard2572.accepted`](proof/Hadamard2572.lean#L2210) | [Apache-2.0](../../LICENSES/Apache-2.0.txt) |

## What to check

In each namespace, `cert.ent i k` is a natural number representing a bit.
On indices below the order $n$, `hadamard` proves that entries are bits
and that each pair of distinct rows agrees in exactly $n/2$ positions.
`hadamard_exists` supplies the existential witness.

Map the bits to signs. Every column now contributes $+1$ for agreement
and $-1$ for disagreement. The sum for different rows is zero. On the
diagonal every term is one. The theorems `orthogonal` and `norm` prove
these statements with the file's `Core.Algebra.CRing` operations, giving
$HH^{\mathsf T}=nI$. The diagonal value is the image of the natural number
$n$ in the ring. In positive characteristic it can vanish.

* [Order 2396](proof/Hadamard2396.lean#L2364) uses a four-by-four array of groups with
  periods 18 and 33 and a border of width 20. The data are repacked from
  [Hanson's published array](https://github.com/roberthansonco/hadamard-2396/tree/38b44246668e6ee6ebcd645cd846a0b0334a1224).
  The checker evaluates `checkPackedVM`.
* [Order 2572](proof/Hadamard2572.lean#L2140) uses an eight-by-eight
  array of blocks of order 321 with a border of width four. Rows and
  columns were reordered and the entries repacked as two circulant and
  two dense tables. The checker evaluates `checkBlockVM`.

The existence proofs depend on the entries in the files. Identifying the
packed data with the authors' original arrangements is a separate matter
of provenance. Neither proof needs the source repository, an external
matrix generator, or a compiled numerical check.

For [optimization problem 23a](https://github.com/teorth/optimizationproblems/blob/ce3f5bfc89f32f8264a8f468eabc867f92e5a777/constants/23a.md)
these proofs cover only orders 2396 and 2572. A claim about the least
missing order requires results for other orders as well. The
[updated survey, p. 10](https://arxiv.org/pdf/2610.27175v3#page=10)
reports a construction of order 2676 by T. Miller.

## Compare the arrays with the original data

We compared all 5,740,816 and 6,615,184 entries with the original
matrices. To repeat the comparison, read the bits using each file's
`cert.ent` definition, map 1 to a positive entry and 0 to a negative
entry, and restore the original ordering before hashing.

Both permutations below map Lean indices to original indices, starting
at zero, and apply to rows and columns alike.

* For 2396, write $i=594p+33t+g$ with $p<4$, $t<18$ and $g<33$.
  The original index is
  $20+594p+297(t\bmod 2)+99(g\bmod 3)+11(t\bmod 9)+(g\bmod 11)$.
  Map the last 20 indices to the first 20 in order. The digest is
  [Hanson's primary digest](https://github.com/roberthansonco/hadamard-2396/blob/38b44246668e6ee6ebcd645cd846a0b0334a1224/README.md#sha-256-digests)
  of row-major bytes, one for a positive entry and zero for a negative entry.
* For 2572, write $i=642p+g$ with $p<4$ and $g<642$.
  The original index is $643p+1+g$. Map the last four indices
  $2568+p$ to $643p$. The digest is
  [Kishan's CSV digest](https://github.com/vatskishan03/Hadamard/blob/d885022144ba6bf4efa8315e14871a3736947527/hadamard/2572/README.md)
  of rows of ASCII `1` or `-1`, separated by commas, with a line feed
  after each row.

The resulting SHA-256 digests in the authors' formats are

```text
2396  1641d7cbc89c8ecff2580dfaff763b26ad8d2caa39e20e7e664a54cb1e3c8c24
2572  ebf232c3f7a8b99e47c25c004cd3a6fd759710c7ce88b856ee4931ac5ed6f8b6
```

These are provenance checks. The Lean proofs do not depend on these digests.

## Replay

From the repository root, with the [pinned Linux tools](../../README.md#reproduce-the-lean-checks)
on the path, run

```sh
./scripts/recheck.sh --strict-lexical --elegance certificates/hadamard
```

The script checks the inputs against [the source record](receipts/originals.json),
builds both files, checks all module constants for axiom dependencies,
runs `leanchecker --fresh` and sends the public theorem closures to
`nanoda_bin` with an empty list of permitted axioms. The two exports have
222 and 205 public theorem roots, respectively, and the external checker
reports 929 and 888 declarations. These counts include dependencies.

For scale, the individual `decide +kernel` checks of the packed
certificates took about 1.3 and 39 seconds in development. The second
used about 8.4 GB of resident memory. Full file elaboration, fresh checking
and export add substantial time. The replay runs the two modules serially
by default.

## Attribution

For order 2572 we follow the [source repository's citation](https://github.com/vatskishan03/Hadamard/blob/d885022144ba6bf4efa8315e14871a3736947527/README.md#citation)
and [author metadata](https://github.com/vatskishan03/Hadamard/blob/d885022144ba6bf4efa8315e14871a3736947527/CITATION.cff#L2-L6),
which give the name Kishan. The [reference for problem 23a](https://github.com/teorth/optimizationproblems/blob/ce3f5bfc89f32f8264a8f468eabc867f92e5a777/constants/23a.md#L61)
cites the same repository under K. Kumar, the form retained in the Lean source.

The Lean formalizations and adaptations are by Natsuki Yamaguchi (2026).
Keep the [order 2396 notice](proof/Hadamard2396.lean.license) and
[order 2572 notice](proof/Hadamard2572.lean.license) with the respective
data. The [data license](https://creativecommons.org/licenses/by/4.0/)
for order 2396 applies here even though its author's verification code
has a different license. This directory contains no upstream verifier code.
