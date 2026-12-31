# Sixteen single-layer weight-four non-CSS square-cover stabilizer codes

The [Lean 4.36.0 proofs](proof/SquareCover.lean) and
[ISO C99 structure checker](c99/square_cover_cert.c) certify rank, symplectic
commutation, single-layer Euclidean locality (check radius at most four in
integer thousandths), local three-axis obstruction to any CSS frame and
conditional Pauli distance consequences across sixteen connected weight-four
square-cover codes (`38-2-7` through `384-6-13`, including `170-2-15` at
$k d^2 / n = 45/17$ and `368-8-11` at $k=8, d=11$).

## Scope

Each code theorem proves that the embedded rows, rational planar coordinates,
right inverse and anticommuting logical pair satisfy the stabilizer and
locality invariants, and derives exact distance conditionally from the
exhaustion hypothesis on lighter nontrivial words. Independent C99 checks
verify the integer packets in [`examples/`](examples/) without external
libraries.

## Reproduce the checks

```sh
d=$(mktemp -d)
cc -std=c99 -O2 -Wall -Wextra -Werror -pedantic-errors \
  certificates/qldpc-square-cover/c99/square_cover_cert.c -o "$d/square"
"$d/square" < certificates/qldpc-square-cover/examples/38-2-7.txt
"$d/square" < certificates/qldpc-square-cover/examples/190-10-7.txt
./scripts/recheck.sh --strict-lexical --elegance certificates/qldpc-square-cover
```

`SquareCover.lean` carries
[`LicenseRef-NatsukiYamaguchi-Academic-NC-1.0`](../../LICENSES/LicenseRef-NatsukiYamaguchi-Academic-NC-1.0.txt).
The C99 checker, scalar slice and example packets carry [MIT](../../LICENSES/MIT.txt).

Natsuki Yamaguchi · [Copull](https://copull.ai) · [Proof repository](https://github.com/copull-ai/proofs)
