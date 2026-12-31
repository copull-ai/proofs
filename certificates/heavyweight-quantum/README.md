# Spectral bounds and two exact lookup minima

The [Lean module](proof/HeavyweightQuantumBounds.lean) treats three different
questions. The [source record](receipts/originals.json) identifies the theorem
names and the exact file checked.

* **How far apart can the energies be?** Under the contraction and
  two-sided approximation hypotheses of
  [`Spectrum.rayleigh`](proof/HeavyweightQuantumBounds.lean#L252), any two
  normalized states satisfy $E(p)-E(m)\le 2(\alpha+\delta)$. The centre
  cancels. An application must supply the normalized pair, contraction,
  nonnegative scale and error inequalities for the same model.
* **When can a conserved term be separated?**
  [`Dynamics.separate`](proof/HeavyweightQuantumBounds.lean#L734) factors
  the flow under the stated algebra, commutation, derivative and adjoint
  conditions. The local phase identities and
  [step envelope](proof/HeavyweightQuantumBounds.lean#L812) give further
  tests for a chosen decomposition.
* **Which lookup layout has the lowest price?** The two fixed
  [menus](proof/HeavyweightQuantumBounds.lean#L974) each contain an outer,
  inner and angle table. Each table allows an address split and a Boolean
  choice of swap strategy. All three tables share a width limit of 20,000.

| Menu | All layouts | Within limit | Minimum price | Width of witness | Next distinct price |
| --- | ---: | ---: | ---: | ---: | ---: |
| Loose | 20,480 | 2,817 | 498,976 | 17,351 | 500,000 |
| Tight | 25,432 | 2,513 | 594,976 | 19,563 | 597,104 |

Both minima occur at splits $(3,6,3)$ with all three flags set. Lean proves
the minima and relates them to a streaming reader. The executable also
counts the feasible layouts and finds the second distinct feasible price.
The costs refer to these menus and their cost model. They give no lower
bound over arbitrary quantum circuits.

## Reproduce the finite search

Run from the repository root with a C99 compiler and exact-width integers.

```sh
d=$(mktemp -d)
cc -std=c99 -O2 -Wall -Wextra -Werror -pedantic-errors \
  certificates/heavyweight-quantum/c99/heavyweight_quantum_cert.c -o "$d/lookup"
"$d/lookup"
```

The [checker](c99/heavyweight_quantum_cert.c) decodes each layout by mixed
radix and computes its price and width. A direct scan and the scalar
function emitted by Lean must agree after each offer, in both traversal
orders. The reader accepts a width through 20,000 and a low field below
$2^{16}$. A high field at least $2^{48}$ cannot improve a 64-bit state.
Boundary cases are checked before either sweep.

[`SelectSwap.readLoose` and `readTight`](proof/HeavyweightQuantumBounds.lean#L1167)
work for any finite stream satisfying `Covers`. Every eligible price must
come from a valid layout, a preferred price must occur, and the initial
state must be at least the minimum. The proof does not require the other
layouts to occur in any particular order. The C program checks both
complete enumerations. No molecular data files are needed.

For the proof replay, use the [pinned tools](../../README.md#reproduce-the-lean-checks)
and run `./scripts/recheck.sh --strict-lexical --elegance certificates/heavyweight-quantum`.
The Lean and C files use the [academic and evaluation license](../../LICENSES/LicenseRef-NatsukiYamaguchi-Academic-NC-1.0.txt).

Natsuki Yamaguchi · [Copull](https://copull.ai) · [Proof repository](https://github.com/copull-ai/proofs)
