# Two-arrival tagged-cycle obstructions and two-strip weight-four stabilizer placements (`[[332,2,21]]` and `[[398,2,23]]`)

The [Lean 4.36.0 development](proof/Routes.lean),
[word-kernel control checker](c99/routes_cert.c),
[tagged-cycle minimum-site solver](c99/crossings.c),
[symplectic span verifier](c99/span.c) and
[planar geometry verifier](c99/strip_structure.c) certify union-billing
inequalities, two-arrival tagged-walk obstructions and conditional code
presentations for single-layer weight-four two-strip non-CSS stabilizer codes
through `[[332,2,21]]` (`code_332_2_21`) and `[[398,2,23]]` (`code_398_2_23`).

## Scope

* **Formal two-strip and tagged-route theorems (`Routes.lean`).** Proves
  charged-union site billing, two-arrival tagged suffix bounds (`two_arrivals`,
  `one_fails`, `screened_join`), reversible symplectic step involutions and
  conditional code theorems (`code_38_2_7` through `code_398_2_23`), compiled
  to seventeen freestanding `uint64_t` scalar functions
  ([`routes_scalar.c`](c99/routes_scalar.c)).
* **Standalone ISO C99 checkers.** [`routes_cert.c`](c99/routes_cert.c) checks
  98,991 word inputs and 59,049 step-reversal identities against the compiled
  scalar slice; [`crossings.c`](c99/crossings.c), [`span.c`](c99/span.c) and
  [`strip_structure.c`](c99/strip_structure.c) verify tagged-cycle site lower
  bounds, symplectic rank and Euclidean check radii.

## Reproduce the checks

```sh
d=$(mktemp -d)
cc -std=c99 -O2 -Wall -Wextra -Werror -pedantic-errors \
  certificates/qldpc-strip-routes/c99/routes_cert.c \
  certificates/qldpc-strip-routes/c99/routes_scalar.c -o "$d/routes"
"$d/routes"
cc -std=c99 -O2 -Wall -Wextra -Werror -pedantic-errors \
  certificates/qldpc-strip-routes/c99/crossings.c -o "$d/crossings"
cc -std=c99 -O2 -Wall -Wextra -Werror -pedantic-errors \
  certificates/qldpc-strip-routes/c99/span.c -o "$d/span"
cc -std=c99 -O2 -Wall -Wextra -Werror -pedantic-errors \
  certificates/qldpc-strip-routes/c99/strip_structure.c -o "$d/strip"
./scripts/recheck.sh --strict-lexical --elegance certificates/qldpc-strip-routes
```

`Routes.lean` carries
[`LicenseRef-NatsukiYamaguchi-Academic-NC-1.0`](../../LICENSES/LicenseRef-NatsukiYamaguchi-Academic-NC-1.0.txt).
The C99 checkers and extracted scalar companion carry [MIT](../../LICENSES/MIT.txt).

Natsuki Yamaguchi · [Copull](https://copull.ai) · [Proof repository](https://github.com/copull-ai/proofs)
