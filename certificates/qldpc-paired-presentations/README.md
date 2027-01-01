# Pair-partition and reflected cyclic weight-eight presentations at lengths 144, 306, 378 and 624

[`PairedPresentations.lean`](proof/PairedPresentations.lean),
[`paired_gaps_cert.c`](c99/paired_gaps_cert.c) and
[`period_wide_cert.c`](c99/period_wide_cert.c) formalize row weight eight,
symplectic commutation, sector-exchange involutions, logical upper witnesses
and erased-sector kernel separation for `[[144,24,14]]`, `[[306,51,22]]`,
`[[378,54,21]]` (`Code378Certified`) and `[[624,104,26]]` (`Code624Certified`).

## Reproduce the checks

```sh
d=$(mktemp -d)
cc -std=c99 -O2 -Wall -Wextra -Werror -pedantic-errors \
  certificates/qldpc-paired-presentations/c99/paired_gaps_cert.c -o "$d/gaps"
"$d/gaps" < certificates/qldpc-paired-presentations/examples/624-104-26-x.css
cc -std=c99 -O2 -Wall -Wextra -Werror -pedantic-errors \
  certificates/qldpc-paired-presentations/c99/paired_parity_test.c \
  certificates/qldpc-paired-presentations/c99/paired_presentations_scalar.c -o "$d/parity"
"$d/parity"
cc -std=c99 -O2 -Wall -Wextra -Werror -pedantic-errors \
  certificates/qldpc-paired-presentations/c99/period_wide_cert.c -o "$d/wide"
"$d/wide" 6 < certificates/qldpc-paired-presentations/examples/378-54-21.txt
"$d/wide" 6 < certificates/qldpc-paired-presentations/examples/576-100-24.txt
./scripts/recheck.sh --strict-lexical --elegance certificates/qldpc-paired-presentations
```

`PairedPresentations.lean`, `paired_gaps_cert.c`, `paired_parity_test.c` and
`period_wide_cert.c` carry
[`LicenseRef-NatsukiYamaguchi-Academic-NC-1.0`](../../LICENSES/LicenseRef-NatsukiYamaguchi-Academic-NC-1.0.txt).
The extracted scalar companion and CSS fixtures carry [MIT](../../LICENSES/MIT.txt).

Natsuki Yamaguchi · [Copull](https://copull.ai) · [Proof repository](https://github.com/copull-ai/proofs)
