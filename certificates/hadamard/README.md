# A Hadamard matrix of order 2396

[Robert Hanson's construction](https://doi.org/10.5281/zenodo.24761030)
specifies the entries. [The Lean proof](proof/Hadamard2396.lean#L2451)
checks a packed representation by kernel reduction and proves existence
and the row Gram identities.

## What to check

[`Hadamard2396.accepted`](proof/Hadamard2396.lean#L2451) evaluates
`checkPackedVM`. The function `cert.ent` assigns a bit to each position.
Distinct rows agree in 1,198 places. Mapping the bits to signs gives
a contribution of $+1$ for agreement and $-1$ for disagreement, so the
off-diagonal inner products vanish. The diagonal sum is the image of
2,396 in the ring and can vanish in positive characteristic.

The theorems [`hadamard_exists`](proof/Hadamard2396.lean#L2457),
[`orthogonal`](proof/Hadamard2396.lean#L2460) and
[`norm`](proof/Hadamard2396.lean#L2466) give the witness and
$HH^{\mathsf T}=2396I$ using the file's `Core.Algebra.CRing` operations.
This is one order in [optimization problem 23a](https://github.com/teorth/optimizationproblems/blob/ce3f5bfc89f32f8264a8f468eabc867f92e5a777/constants/23a.md).
Determining the least missing order requires results for other orders.

## Compare the array with the published data

The [representation](proof/Hadamard2396.lean#L2364) uses four groups on
each axis with periods 18 and 33 and a border of width 20.
To restore [the original order](https://github.com/roberthansonco/hadamard-2396/tree/38b44246668e6ee6ebcd645cd846a0b0334a1224),
use the same permutation for rows and columns. For the zero-based Lean
index $i=594p+33t+g$ with $p<4$, $t<18$ and $g<33$, the original index is

$$20+594p+297(t\bmod 2)+99(g\bmod 3)+11(t\bmod 9)+(g\bmod 11).$$

Map the last 20 indices to the first 20 in order. Encode the 5,740,816
entries as row-major bytes, one for a positive entry and zero for a
negative entry. [Hanson's primary digest](https://github.com/roberthansonco/hadamard-2396/blob/38b44246668e6ee6ebcd645cd846a0b0334a1224/README.md#sha-256-digests)
is `1641d7cbc89c8ecff2580dfaff763b26ad8d2caa39e20e7e664a54cb1e3c8c24`.
This comparison checks provenance. The proof uses the entries themselves.

## Replay

From the repository root with the [pinned tools](../../README.md#reproduce-the-lean-checks), run

```sh
./scripts/recheck.sh --strict-lexical --elegance certificates/hadamard
```

The [verification record](receipts/originals.json) binds the file digest
to the all-constant axiom audit and the external replay of the public
theorem closure. The latter includes dependencies.

## Attribution

Matrix data by Robert Hanson (2026), adapted and formalized by Natsuki
Yamaguchi (2026). Keep the [notice](proof/Hadamard2396.lean.license) and
[CC BY 4.0 terms](../../LICENSES/CC-BY-4.0.txt) with the file.
The directory contains no upstream verifier code.

The [previous edition](https://github.com/copull-ai/proofs/tree/630c1c4320202f2bc55de98368ee5420284cdb68/certificates/hadamard)
also contained an order 2572 construction by
[Kishan](https://github.com/vatskishan03/Hadamard/tree/d885022144ba6bf4efa8315e14871a3736947527/hadamard/2572),
cited as K. Kumar in the problem reference. The data, proof and notices
for that construction remain in that edition.
