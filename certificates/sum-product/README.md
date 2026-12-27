# Solymosi’s sum-product bound

Let $A$ be a set of $n\ge1$ distinct positive integers.
If both $|A+A|$ and $|A\cdot A|$ are at most $m$, then

$$
n^4\le (1+\lfloor\log_2 n\rfloor)m^3.
$$

`solymosi_four_thirds` formalizes this form of Solymosi’s theorem.
`solymosi_energy_bound` gives the multiplicative energy bound.
The hypotheses include strict positivity. The C99 program checks
explicit finite examples and negative controls.

## Files and SHA-256

- [proof/SolymosiSumProduct.lean](proof/SolymosiSumProduct.lean) `95e6afd9276d23fcfa4ce66621a85ceb3ca870e0beac2c9161e1891027f85a4d`
- [sum_product_energy_check.c](sum_product_energy_check.c) `9937cc4da3c5e597567a6ea3093fe673d8e9d6e33034cdecd7e15c1b56b26450`
- [proof/scope.json](proof/scope.json) `9430f4b2b92e12e487dfaa0be2051608798823107cc3c61426893c85dc2a3029`
- [receipts/originals.json](receipts/originals.json) `20a5e7829d00c4119ff3a3537fcb14c950fb3aea05e02e4c40373a959bec42ad`

## Verification

Run from the repository root with Lean 4.36.0 on Linux.
The recorded module audit found no axiom dependencies among
212 constants, including generated declarations.
The external kernel check covers the dependency closure of all
117 public theorems.

```sh
./scripts/recheck.sh --strict-lexical --elegance certificates/sum-product
cd certificates/sum-product
set -e
check=$(mktemp)
trap 'rm -f "$check"' EXIT
cc -std=c99 -O2 -Wall -Wextra -Werror -pedantic-errors sum_product_energy_check.c -o "$check" && "$check"
```

[Natsuki Yamaguchi, Copull](https://copull.ai) · [MIT](../../LICENSES/MIT.txt)
