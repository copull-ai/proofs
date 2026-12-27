# Lower bounds on Boolean sensitivity

Let $B_d$ denote the maximum sensitivity among Boolean functions
of real degree at most $d$. The source certifies the following
lower bounds, in order from $d=2$ through $16$.

$$
3,\ 6,\ 9,\ 13,\ 18,\ 22,\ 27,\ 36,\ 39,\ 45,\ 54,\ 60,\ 68,\ 78,\ 84.
$$

`master_2` through [`master_16`](proof/DegreeSensitivity.lean#L1397) exhibit sensitivity at the origin.
`kushilevitz_tower` gives $B_{3^k}\ge 6^k$ for every natural $k$.
The six-variable example and the tower are due to Kushilevitz.
These lower bounds do not establish the maximum in general.
The C99 program checks the finite witnesses and damaged controls.

## Files and SHA-256

- [proof/DegreeSensitivity.lean](proof/DegreeSensitivity.lean) `2a3e3e82958d3bae3c87a2af8ec5dfb70428fae7be5909e5bb60a972603b9183`
- [degree_sensitivity_cert.c](degree_sensitivity_cert.c) `3f9d6cb475f26470e3b3086730e83c98c246fa3b666dad71b17ca6ef0b9e43cd`
- [proof/scope.json](proof/scope.json) `b83bcb8061e21327262789332bc7fb1fb5863b93fd2c66f3c5dcd833bedbe81c`
- [receipts/originals.json](receipts/originals.json) `a1aa2e7e58b40d49b722154209e902cd4c9ddcd19431786b206e08a968aff588`

## Verification

Run from the repository root with Lean 4.36.0 on Linux.
The recorded module audit found no axiom dependencies among
591 constants, including generated declarations.
The external kernel check covers the dependency closure of all
227 public theorems.

```sh
./scripts/recheck.sh --strict-lexical --elegance certificates/degree-sensitivity
cd certificates/degree-sensitivity
set -e
check=$(mktemp)
trap 'rm -f "$check"' EXIT
cc -std=c99 -O2 -Wall -Wextra -Werror -pedantic-errors degree_sensitivity_cert.c -o "$check" && "$check"
```

[Natsuki Yamaguchi, Copull](https://copull.ai) · [MIT](../../LICENSES/MIT.txt)
