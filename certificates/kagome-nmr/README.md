# Discrete bounds for the Kagome and NMR spin networks

The [Lean proofs](proof/KagomeNmrBounds.lean) and
[integer checker](c99/kagome_nmr_cert.c) use a fixed wire order.
The Kagome instance has 48 sites, two spins per site, 81 bonds and
372 terms. The ten-spin NMR instance has 54 terms. The files address
the structure and cost of these instances under explicit rules.

## What the bounds say

* [Kagome](proof/KagomeNmrBounds.lean#L388) has a four-colour
  partition. The [matching lower bound](proof/KagomeNmrBounds.lean#L487)
  rules out three colours for the same edges and conflict relation.
  [The two sheets](proof/KagomeNmrBounds.lean#L2452) have joint
  maximum size 94 under the stated independence condition.
* [NMR](proof/KagomeNmrBounds.lean#L724) has two charge groups
  of sizes eight and two. The [residual minimum](proof/KagomeNmrBounds.lean#L824)
  is six under the allowed field shifts.
  [Longitudinal and transverse plans](proof/KagomeNmrBounds.lean#L1321)
  attain the minimum layer counts three and two in the specified plan model.
* [Work.floor](proof/KagomeNmrBounds.lean#L2189) requires a trace,
  order at least six, at least twelve sweeps and the stated charge for
  completed visits. The six bills then total at least **125,553,848**.
  This exceeds 120,000,000 for any budget that must cover those bills.
  Changing the traversal or pricing assumptions can change the conclusion.
* [Capacity.allStates](proof/KagomeNmrBounds.lean#L2252) distinguishes
  all counts from 0 to 372 for the capped-count observation. A fixed-length
  encoding needs at least nine bits. This concerns the counter state alone.
  Time, total memory use and circuit depth are different quantities.

## The counter used in the audit

Every insertion into either table advances the term count with the
scalar function emitted by Lean for [`SpinNetwork.Capacity.kernel`](proof/KagomeNmrBounds.lean#L87).
The C caller checks the available array space before insertion. It also
checks all 373 counter states against increments from 0 to 373 and the
maximum 64-bit input. The [counter theorem](proof/KagomeNmrBounds.lean#L74)
and its word-level implementation concern this operation. Geometry,
term construction, pricing and file parsing have separate checks.

## Run the integer audit

From the repository root, with an ISO C99 compiler, run

```sh
d=$(mktemp -d)
cc -std=c99 -O2 -Wall -Wextra -Werror -pedantic-errors \
  certificates/kagome-nmr/c99/kagome_nmr_cert.c -o "$d/networks"
"$d/networks"
```

The default run checks the embedded discrete data and emits one JSON
record. It counts 1,476 anticommuting Kagome pairs and 252 NMR pairs.
The `measured` fields describe particular circuit records. Conditional
costs depend on the decomposition and pricing rules. Neither the circuit
records nor the graph bounds certify physical accuracy or an optimum
over all circuits.

The optional `--hamiltonians K.json N.json` and
`--match K0|K50|N10 FILE` modes compare user-supplied data to the signed
terms or recorded counts. The circuit files are separate inputs. No
download or simulator is needed for the default run.

For a separate [Lean replay](../../README.md#reproduce-the-lean-checks),
run `./scripts/recheck.sh --strict-lexical --elegance certificates/kagome-nmr`.
The [verification record](receipts/originals.json) identifies the roots
and the exact source digest. Both program files carry the
[academic and evaluation license](../../LICENSES/LicenseRef-NatsukiYamaguchi-Academic-NC-1.0.txt).

Natsuki Yamaguchi · [Copull](https://copull.ai) · [Proof repository](https://github.com/copull-ai/proofs)
