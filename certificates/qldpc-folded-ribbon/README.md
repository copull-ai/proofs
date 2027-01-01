# Panel-sharing obstructions and diagonal covers on rectangular ribbons

[`Ribbon.lean`](proof/Ribbon.lean) and [`diagonal_cover_cert.c`](c99/diagonal_cover_cert.c)
formalize admissibility inequalities, panel-sharing obstructions and saturating
word transitions on rectangular stabilizer ribbons, together with finite
diagonal-cover checks for opposite-slope site pairings across side lengths
$2 \le a \le 40$.

## Scope

The Lean theorems (`QldpcCongruentProof.Ribbon.obstruction`, `threshold`,
`shortPanel`, `longPanel`, `exactStep`, `allTime`) prove the arithmetic
obstruction and its division-free word implementation (`ribbon_scalar.c`) under
explicit admissibility hypotheses. `diagonal_cover_cert.c` checks the
rectangular diagonal-cover graph and unit-cost Pauli-$Y$ edge pairings across
all $2 \le a \le 40$.

## Reproduce the checks

```sh
d=$(mktemp -d)
cc -std=c99 -O2 -Wall -Wextra -Werror -pedantic-errors \
  certificates/qldpc-folded-ribbon/c99/diagonal_cover_cert.c -o "$d/diag"
"$d/diag" --rows 8
cc -std=c99 -O2 -Wall -Wextra -Werror -pedantic-errors \
  certificates/qldpc-folded-ribbon/c99/ribbon_scalar_test.c \
  certificates/qldpc-folded-ribbon/c99/ribbon_scalar.c -o "$d/rtest"
"$d/rtest"
./scripts/recheck.sh --strict-lexical --elegance certificates/qldpc-folded-ribbon
```

`Ribbon.lean` and `diagonal_cover_cert.c` carry
[`LicenseRef-NatsukiYamaguchi-Academic-NC-1.0`](../../LICENSES/LicenseRef-NatsukiYamaguchi-Academic-NC-1.0.txt).
The extracted scalar companion and scalar test driver carry [MIT](../../LICENSES/MIT.txt).

Natsuki Yamaguchi · [Copull](https://copull.ai) · [Proof repository](https://github.com/copull-ai/proofs)
