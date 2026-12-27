# Three independent classes of order 11

The discriminant is $-34445223587$. In the explicit lattice model,
`powers_of_generators` verifies principality of the three eleventh
powers. [`rank_three`](proof/ClassGroupRank11Rank3.lean#L2591) verifies nonprincipality for the 1,330 nonzero
exponent triples with entries in $\{0,\ldots,10\}$.

Under the ideal class interpretation this gives 11-rank at least
three for this imaginary quadratic field. The exact rank is not
claimed. The C99 checker verifies the supplied numerical witness.
It checks each discriminant exactly and also compares the low
64 bits using [`discWord`](proof/ClassGroupRank11Rank3.lean#L2599).

## Files and SHA-256

- [proof/ClassGroupRank11Rank3.lean](proof/ClassGroupRank11Rank3.lean) `dbf7280037b2ce359e66d72b8b2b35130e045742e8722e3e60bc54eb02ed6f5e`
- [class_group_rank_check.c](class_group_rank_check.c) `a349b70e55dc5a0a1129255230282848344be5c435e601200693665c2227f00c`
- [witness.txt](witness.txt) `beffa99e61d7d2c5bf29d61baf74790dec159b957f4efe4236d11d1f2c54aac9`
- [proof/scope.json](proof/scope.json) `dc9c6bd09e6b6895f847581a0ac680f0046124a463983102c53f5bf8dfb87076`
- [receipts/originals.json](receipts/originals.json) `c19946d7f53aafdc93116c6b2b5870666b1558d9b42860e6432b9c540fb32f18`

## Verification

Run from the repository root with Lean 4.36.0 on Linux.
The recorded module audit found no axiom dependencies among
713 constants, including generated declarations.
The external kernel check covers the dependency closure of all
327 public theorems.

```sh
./scripts/recheck.sh --strict-lexical --elegance certificates/class-group
cd certificates/class-group
set -e
check=$(mktemp)
trap 'rm -f "$check"' EXIT
cc -std=c99 -O2 -Wall -Wextra -Werror -pedantic-errors class_group_rank_check.c -o "$check" && "$check" witness.txt
```

[Natsuki Yamaguchi, Copull](https://copull.ai) · [MIT](../../LICENSES/MIT.txt)
