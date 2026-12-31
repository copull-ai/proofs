# Two-layer folded planar stabilizer and CSS codes of weight six and eight

The [Lean 4.36.0 development](proof/BilayerCodeBounds.lean),
[orbit expander](c99/bilayer_generate.c) and
[ISO C99 certificate checker](c99/bilayer_cert.c) formalize symplectic
orthogonality, folded two-layer Euclidean locality, quaternary MacWilliams
identities and exact parameter records for sixteen two-layer planar codes
(`200-25-11`, `216-24-13`, `225-25-13`, `234-26-14`, `243-27-13`,
`216-36-14`, `288-48-16`, `802-80-16` and companion bilayer constructions).

## Reproduce the checks

```sh
d=$(mktemp -d)
cc -std=c99 -O2 -Wall -Wextra -Werror -pedantic-errors \
  certificates/qldpc-bilayer/c99/bilayer_generate.c -o "$d/gen"
cc -std=c99 -O2 -Wall -Wextra -Werror -pedantic-errors \
  certificates/qldpc-bilayer/c99/bilayer_cert.c -o "$d/check"
"$d/gen" certificates/qldpc-bilayer/examples/200-25-11.orbit > "$d/200.bilayer"
"$d/gen" certificates/qldpc-bilayer/examples/216-24-13.orbit > "$d/216.bilayer"
"$d/check" "$d/200.bilayer" "$d/216.bilayer"
./scripts/recheck.sh --strict-lexical --elegance certificates/qldpc-bilayer
```

`BilayerCodeBounds.lean`, `bilayer_cert.c` and `bilayer_generate.c` carry
[`LicenseRef-NatsukiYamaguchi-Academic-NC-1.0`](../../LICENSES/LicenseRef-NatsukiYamaguchi-Academic-NC-1.0.txt).
The scalar companion and orbit fixtures carry [MIT](../../LICENSES/MIT.txt).

Natsuki Yamaguchi · [Copull](https://copull.ai) · [Proof repository](https://github.com/copull-ai/proofs)
