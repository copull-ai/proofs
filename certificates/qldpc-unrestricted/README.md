# Cyclic weight-eight CSS codes at lengths 300, 324, 520 and 576

Four zero-axiom Lean 4.36.0 developments
([`Code300.lean`](proof/Code300.lean), [`Code324.lean`](proof/Code324.lean),
[`Code520.lean`](proof/Code520.lean), [`Code576.lean`](proof/Code576.lean))
and the [ISO C99 cyclic distance verifier](c99/css_cert.c) certify cyclic
seed tables, row weight eight, linear independence, orbit orthogonality,
logical upper witnesses and kernel distance lower bounds for `[[300,50,16]]`,
`[[324,54,18]]`, `[[520,104,20]]` and `[[576,100,24]]`.

## Reproduce the checks

```sh
d=$(mktemp -d)
cc -std=c99 -O2 -Wall -Wextra -Werror -pedantic-errors \
  certificates/qldpc-unrestricted/c99/css_cert.c -o "$d/css"
"$d/css" 4 < certificates/qldpc-unrestricted/examples/300-50-16-x.css
cc -std=c99 -O2 -Wall -Wextra -Werror -pedantic-errors \
  certificates/qldpc-unrestricted/c99/parity_test.c \
  certificates/qldpc-unrestricted/c99/unrestricted_parity_scalar.c -o "$d/parity"
"$d/parity"
./scripts/recheck.sh --strict-lexical --elegance certificates/qldpc-unrestricted
```

The four Lean modules, `css_cert.c` and `parity_test.c` carry
[`LicenseRef-NatsukiYamaguchi-Academic-NC-1.0`](../../LICENSES/LicenseRef-NatsukiYamaguchi-Academic-NC-1.0.txt).
The extracted scalar companion and example fixture carry [MIT](../../LICENSES/MIT.txt).

Natsuki Yamaguchi · [Copull](https://copull.ai) · [Proof repository](https://github.com/copull-ai/proofs)
