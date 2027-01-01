# Tilted toric weight-four CSS codes and two-strip planar stabilizer packets

The [Lean 4.36.0 development](proof/Tilted.lean),
[word-kernel test program](c99/tilted_torus_cert.c) and
[two-strip planar structure checker](c99/strip_structure.c) certify twelve
single-layer weight-four tilted toric CSS instances (`[[d^2+1, 2, d]]` for odd
$d \in \{9, 11, \dots, 31\}$, from `82-2-9-b` through `962-2-31`), winding
thresholds, all-budget least-cost comparisons and companion single-layer
weight-four two-strip non-CSS stabilizer placements (`218-2-17` and
`272-2-19`).

## Scope

* **Tilted toric family (`Tilted.lean`).** Certifies conditional code instances
  `replay_82_2_9` through `replay_962_2_31`, component pricing, winding
  thresholds and lossless 64-bit word invariants across seventeen compiled
  scalar functions ([`tilted_scalar.c`](c99/tilted_scalar.c)).
* **Two-strip planar stabilizer checks.** [`strip_structure.c`](c99/strip_structure.c),
  [`distinct.c`](c99/distinct.c) and [`images.c`](c99/images.c) independently
  verify rank, symplectic commutation, single-layer Euclidean check radius at
  most four in integer millionths and local three-axis CSS obstructions on
  [`examples/218-2-17.txt`](examples/218-2-17.txt) and
  [`examples/272-2-19.txt`](examples/272-2-19.txt).

## Reproduce the checks

```sh
d=$(mktemp -d)
cc -std=c99 -O2 -Wall -Wextra -Werror -pedantic-errors \
  certificates/qldpc-tilted-torus/c99/tilted_torus_cert.c \
  certificates/qldpc-tilted-torus/c99/tilted_scalar.c -o "$d/tilted"
"$d/tilted"
cc -std=c99 -O2 -Wall -Wextra -Werror -pedantic-errors \
  certificates/qldpc-tilted-torus/c99/strip_structure.c -o "$d/strip"
"$d/strip" < certificates/qldpc-tilted-torus/examples/218-2-17.txt
"$d/strip" < certificates/qldpc-tilted-torus/examples/272-2-19.txt
./scripts/recheck.sh --strict-lexical --elegance certificates/qldpc-tilted-torus
```

`Tilted.lean` carries
[`LicenseRef-NatsukiYamaguchi-Academic-NC-1.0`](../../LICENSES/LicenseRef-NatsukiYamaguchi-Academic-NC-1.0.txt).
The C99 checkers, scalar companion and integer fixtures carry [MIT](../../LICENSES/MIT.txt).

Natsuki Yamaguchi · [Copull](https://copull.ai) · [Proof repository](https://github.com/copull-ai/proofs)
