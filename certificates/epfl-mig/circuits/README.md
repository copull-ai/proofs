# Equivalence certificates for EPFL circuits

The five networks preserve every output in the declared input order. The table compares majority-gate counts and logic depth with the [fixed size profile](https://github.com/lsils/benchmarks-mig/blob/f36d570858b3a686fdf1e850b02f72f14ca90d49/min_size/Profile.md). Gate counts exclude wires and complemented edges. Depth can increase when gate count falls.

| Circuit | Inputs → outputs | Gates before → after | Fewer gates | Depth before → after | Verification |
|---|---:|---:|---:|---:|---|
| [sin](sin/network.v) | 24 → 25 | 3,727 → 3,581 | 3.92% | 154 → 226 | All 2²⁴ inputs and a refutation |
| [mem_ctrl](mem_ctrl/network.v) | 1,204 → 1,231 | 6,601 → 6,364 | 3.59% | 30 → 26 | All-output refutation |
| [log2](log2/network.v) | 32 → 32 | 21,809 → 19,233 | 11.81% | 196 → 181 | All 2³² inputs |
| [div](div/network.v) | 128 → 128 | 12,320 → 10,334 | 16.12% | 2,328 → 2,268 | All-output refutation |
| [sqrt](sqrt/network.v) | 128 → 64 | 12,210 → 10,333 | 15.37% | 2,229 → 2,206 | All-output refutation |

## Reproduce the checks

Run from this directory on a machine with a C99 compiler, a POSIX shell, gzip and either sha256sum or shasum. The default run covers all five circuits. The script prints the directory containing the reconstructed formulas, port maps and logs. Allow about 300 MB of scratch space.

```sh
sh replay.sh
sh replay.sh sin
SANITIZE=1 sh replay.sh short
```

The last command needs a compiler supporting undefined-behavior checks. The short run samples the first and last groups for log2 and performs the complete checks for the other four circuits. Individual circuit names are also accepted. Test failures return a nonzero exit status.

## What is compared

The [reference files](https://github.com/lsils/benchmarks/tree/82d8cc6910419298e713a46644ed59fd3df53038) are the original BLIF files under `arithmetic` and `random_control`. For each reference the script rebuilds `pins.tsv` and `metrics.tsv`. Each pin row contains a direction, a zero-based index, the BLIF name and the Verilog name. An index denotes the same bit on both sides, with no free inputs at internal cuts. For division the first 64 outputs are quotient bits, followed by 64 remainder bits. The memory controller is compared as a combinational circuit.

The two parsers accept the forms in this package. The Verilog reader checks the entire module header, input and output declarations, signs and majority expressions. Counts in `metrics.tsv` distinguish all logic nodes from those reachable from outputs. The reference column counts BLIF logic nodes. The comparison table above uses the published majority-gate counts as its baseline.

For four circuits, `compare.c` rebuilds a joint Boolean graph, verifies the local truth-table covers and asserts that some output pair differs. The script verifies the digest of that formula and the decompressed certificate. `rup.c` checks each positive-hint reverse unit propagation step through the final empty clause. Negating an output, swapping the first two ports or truncating a trace must fail.

For sine, `all24.c` also evaluates both networks using 64-bit bit planes. For log2, `all32.c` fixes all 16,384 assignments of the upper 14 bits, reduces the gates and compares all 262,144 assignments of the remaining bits for each group. Bit zero varies fastest. The ranges in `log2/coverage.tsv` are half open. The combined check covers 137,438,953,472 output bits and reports a concrete input and output index on any difference. These claims concern the specified Boolean functions, including boundary values.

## Lean 4.36.0

[ArithmeticCircuits.lean](../proof/ArithmeticCircuits.lean) gives general soundness theorems with no imports. Run `lean ../proof/ArithmeticCircuits.lean` in the indicated toolchain.

* `Circuit.allInputs` turns exhaustive binary branching into equality of the ordered output lists for every input of the specified length.
* `Circuit.atLane` relates Boolean evaluation to one lane of the parallel selector. `Circuit.covered` additionally requires coverage of the input domain and equality on all batches.
* `CheckedRup.refutes_sound` establishes unsatisfiability from a successful refutation. `Circuit.sameOutputs` requires a topologically ordered selector graph, bounded output indices and an accepted refutation for the selector comparison formula.

The C99 checks bind the concrete files and the ordered ports. The Lean results concern the abstract circuits and proof checker. The external checker uses compressed gate formulas. Lean does not parse the files or replay those large traces, and the C99 implementation is outside the kernel proof.

## Sources and license

[MIT](LICENSE) applies to the new code. The [reference license](LICENSE.reference) accompanies the upstream data. The memory controller also uses the official [size](https://github.com/lsils/benchmarks/blob/82d8cc6910419298e713a46644ed59fd3df53038/best_results/size/mem_ctrl_size_2026.blif) and [depth](https://github.com/lsils/benchmarks/blob/82d8cc6910419298e713a46644ed59fd3df53038/best_results/depth/mem_ctrl_depth_2026.blif) versions. Each equivalence check uses the original reference.
