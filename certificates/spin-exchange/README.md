# Spin exchange

[SpinExchange.lean](proof/SpinExchange.lean) uses Lean 4.36.0 with the implicit initial environment. The [declaration record](receipts/originals.json) lists nine entry points.

- `Exchange.productAssoc`, `productSwap` and `crossJoin` describe signed products of binary Pauli labels in X-before-Z order. The sign counts the parity of first-factor Z positions that meet second-factor X positions.
- `Exchange.commutatorBound` bounds an arbitrary finite nesting of commutators of sums. It assumes a signed multiplication law, linearity of the commutator in each argument, and explicit bounds for the size of sums, differences and products. A commuting pair costs zero. An anticommuting pair costs at most twice the product of the two bounds.
- `Exchange.relativePhase`, `restore` and `pairedPhase` prove the reversible bit identities. With bits interpreted as integers, the sum of d, (if b then a else c), and (if c then b else 1−d) equals 1 + ab + cd.
- `Exchange.tallyExact` evaluates the recorded per-step T counts and T depths over 4,240 steps. The paired layout uses 946,117,840 T gates at depth 20,640,320. The parallel layout uses 731,255,840 at depth 11,723,600.
- `Exchange.spinError` assumes a triangle inequality, a nonexpansive ideal step and three local bounds. In units of 10⁻¹⁸ the resulting total bounds are 880,592,028,022,880 and 859,388,514,203,440 respectively. Both are below 10⁻³ in unscaled units. Deriving the three analytical inputs from a Hamiltonian is outside this theorem.

The phase check calls the generated Boolean functions `Exchange.toggle`,
`Exchange.first` and `Exchange.second` on all 16 input patterns. Their
C representation uses `uint8_t` values 0 and 1. The proof of the paired
phase identity applies to every natural repetition count. The other
finite checks in the program use handwritten integer arithmetic.

The [C99 checker](spin_cert.c) verifies the phase identities, signed products on three sites, the 100-site ring and its nonzero ordered commutators through four terms. It checks the recorded gate counts and outward rounding of six binary64 input bounds using integer arithmetic. Exit status zero means all embedded checks passed.

```sh
# From this certificate directory, using the repository tools
../../scripts/recheck.sh --strict-lexical --elegance certificates/spin-exchange
cc -std=c99 -O2 -Wall -Wextra -Werror -pedantic-errors spin_cert.c -o spin_cert
./spin_cert
```

MIT · Natsuki Yamaguchi · [Copull](https://copull.ai)
