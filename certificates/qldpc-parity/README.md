# Distinguished-site parity accounting and the `18k <= n` weight-four planar CSS rate bound

The [Lean 4.36.0 development](proof/Parity.lean),
[word-kernel control checker](c99/parity_cert.c),
[group-budget checker](c99/parity_groups.c) and
[local graphic distance checker](c99/parity_grid.c) certify distinguished-site
charge accounting, prefix reserve invariants and the conditional linear rate
bound $18k \le n$ under the stated finite planar weight-four CSS incidence and
measurement hypotheses.

## Scope

* **Formal parity accounting (`Parity.lean`).** Proves exact integer charge
  conservation, distinguished-site event indicators, reserve tracking and
  conditional rate inequalities (`CopullParity.sharp`, `natural_rate`,
  `measured_rate`, `reviewed_rate`, `review_truth`), compiled to eighteen
  freestanding `uint64_t` scalar functions ([`parity_scalar.c`](c99/parity_scalar.c)).
* **Standalone ISO C99 controls.** [`parity_cert.c`](c99/parity_cert.c) checks
  59,049 five-word boundary tuples, 4,194,304 sixteen-step prefixes and 524,288
  reserve prefixes against the compiled scalar slice; [`parity_groups.c`](c99/parity_groups.c)
  audits 34,992 group-charge combinations and 262,144 combined prefixes;
  [`parity_grid.c`](c99/parity_grid.c) verifies local basis-direction inequalities
  and dual graphic distance controls.

## Reproduce the checks

```sh
d=$(mktemp -d)
cc -std=c99 -O2 -Wall -Wextra -Werror -pedantic-errors \
  certificates/qldpc-parity/c99/parity_cert.c \
  certificates/qldpc-parity/c99/parity_scalar.c -o "$d/parity"
"$d/parity"
cc -std=c99 -O2 -Wall -Wextra -Werror -pedantic-errors \
  certificates/qldpc-parity/c99/parity_groups.c \
  certificates/qldpc-parity/c99/parity_scalar.c -o "$d/groups"
"$d/groups"
cc -std=c99 -O2 -Wall -Wextra -Werror -pedantic-errors \
  certificates/qldpc-parity/c99/parity_grid.c \
  certificates/qldpc-parity/c99/parity_scalar.c -o "$d/grid"
"$d/grid"
./scripts/recheck.sh --strict-lexical --elegance certificates/qldpc-parity
```

`Parity.lean` carries
[`LicenseRef-NatsukiYamaguchi-Academic-NC-1.0`](../../LICENSES/LicenseRef-NatsukiYamaguchi-Academic-NC-1.0.txt).
The C99 checkers and extracted scalar companion carry [MIT](../../LICENSES/MIT.txt).

Natsuki Yamaguchi · [Copull](https://copull.ai) · [Proof repository](https://github.com/copull-ai/proofs)
