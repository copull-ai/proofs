# Weight-four and planar tradeoff bounds for qubit stabilizer codes

The [Lean 4.36.0 development](proof/QldpcWeightFourAndBptBounds.lean) and
[ISO C99 checker](c99/qldpc_bounds_cert.c) establish conditional rate,
distance, duality and planar spatial tradeoff inequalities for finite
stabilizer and CSS check systems, together with exact word-level threshold
transitions in [`QuantumBounds.wordStep`](c99/qldpc_bounds_scalar.c).

## Scope

* **Planar and two-layer tradeoffs.** Under explicit Euclidean interaction
  radii, bounding boxes and disjoint union partitions, the theorems bound
  $k d^2$ and minimum block length in terms of check weight and geometric
  slices.
* **Weight-four and quaternary dual identities.** Exact integer and modular
  identities link stabilizer weight enumerators, shadow polynomials and
  single-layer weight-four structural obstructions.
* **Machine-word step.** `l_QuantumBounds_wordStep` compiles to a division-free
  64-bit scalar function with zero runtime dependencies.

## Reproduce the checks

```sh
d=$(mktemp -d)
cc -std=c99 -O2 -Wall -Wextra -Werror -pedantic-errors \
  certificates/qldpc-bounds/c99/qldpc_bounds_cert.c -o "$d/bounds"
"$d/bounds" boundary
"$d/bounds" spectrum
./scripts/recheck.sh --strict-lexical --elegance certificates/qldpc-bounds
```

The Lean proof and C99 checker carry
[`LicenseRef-NatsukiYamaguchi-Academic-NC-1.0`](../../LICENSES/LicenseRef-NatsukiYamaguchi-Academic-NC-1.0.txt).
The extracted scalar companion carries [MIT](../../LICENSES/MIT.txt).

Natsuki Yamaguchi · [Copull](https://copull.ai) · [Proof repository](https://github.com/copull-ai/proofs)
