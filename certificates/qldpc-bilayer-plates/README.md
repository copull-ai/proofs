# Folded two-layer stabilizer plate records for `[[195,40,14]]` and `[[234,27,14]]`

The [Lean 4.36.0 development](proof/Plates.lean),
[orbit expander](c99/plates_bilayer_generate.c) and
[ISO C99 bilayer certificate checker](c99/plates_bilayer_cert.c) certify
logical operator pairs, one-site exclusions, symplectic sheet criteria,
rational triangular/Kagome grid coordinates and reversible readout pulses for
folded two-layer weight-six and weight-eight stabilizer plates (`[[195,40,14]]`,
`[[234,27,14]]` and `[[300,50,16]]`).

## Reproduce the checks

```sh
d=$(mktemp -d)
cc -std=c99 -O2 -Wall -Wextra -Werror -pedantic-errors \
  certificates/qldpc-bilayer-plates/c99/plates_bilayer_generate.c -o "$d/gen"
cc -std=c99 -O2 -Wall -Wextra -Werror -pedantic-errors \
  certificates/qldpc-bilayer-plates/c99/plates_bilayer_cert.c -o "$d/check"
"$d/gen" certificates/qldpc-bilayer-plates/examples/195-40-14.orbit > "$d/195.bilayer"
"$d/gen" certificates/qldpc-bilayer-plates/examples/234-27-14.orbit > "$d/234.bilayer"
"$d/check" "$d/195.bilayer" "$d/234.bilayer"
cc -std=c99 -O2 -Wall -Wextra -Werror -pedantic-errors \
  certificates/qldpc-bilayer-plates/c99/plates_scalar_test.c \
  certificates/qldpc-bilayer-plates/c99/plates_scalar.c -o "$d/ptest"
"$d/ptest"
./scripts/recheck.sh --strict-lexical --elegance certificates/qldpc-bilayer-plates
```

`Plates.lean`, `plates_bilayer_cert.c` and `plates_bilayer_generate.c` carry
[`LicenseRef-NatsukiYamaguchi-Academic-NC-1.0`](../../LICENSES/LicenseRef-NatsukiYamaguchi-Academic-NC-1.0.txt).
The extracted scalar companion, test driver and orbit fixtures carry [MIT](../../LICENSES/MIT.txt).

Natsuki Yamaguchi · [Copull](https://copull.ai) · [Proof repository](https://github.com/copull-ai/proofs)
