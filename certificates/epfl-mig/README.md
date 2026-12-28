# Eight arithmetic and control networks

The [fixed size profile](https://github.com/lsils/benchmarks-mig/blob/f36d570858b3a686fdf1e850b02f72f14ca90d49/min_size/Profile.md) counts 197,201 majority gates across these eight circuits. The attached networks use 151,767, a reduction of 45,434. Complemented edges and wires are free. The gate counts do not measure delay.

| Circuit | Reference gates | Gates | Depth |
|---|---:|---:|---:|
| [sin](circuits/sin/network.v) | 3727 | 3581 | 226 |
| [mem_ctrl](circuits/mem_ctrl/network.v) | 6601 | 6364 | 26 |
| [square](arithmetic/square/network.v) | 8060 | 6412 | 131 |
| [multiplier](arithmetic/multiplier/network.v) | 17110 | 11598 | 134 |
| [log2](circuits/log2/network.v) | 21809 | 19233 | 181 |
| [div](circuits/div/network.v) | 12320 | 10334 | 2268 |
| [sqrt](circuits/sqrt/network.v) | 12210 | 10333 | 2206 |
| [hyp](arithmetic/hyp/network.v) | 115364 | 83912 | 8775 |

The 6-input LUT mappings are [sin](sine/network.blif) at 733 cells and 72 levels, and [mem_ctrl](memory/size/network.blif) at 1577 and 46 or [1653 and 5](memory/depth/network.blif). The sin file has 734 driven signals including an alias. The three mappings miss the targets of 569, 1528 and 1588 respectively. The controller used both official 2026 mappings listed in the [source notes](circuits/README.md). The reference for each check is the [original benchmark](https://github.com/lsils/benchmarks/tree/82d8cc6910419298e713a46644ed59fd3df53038). The reference license is supplied separately.

## Check the files

Run these commands from this directory with a C99 compiler, gzip and standard shell utilities.

~~~sh
sha256sum -c SHA256SUMS
sh replay.sh
~~~

Use `sh replay.sh short` to sample two log2 groups and run all other checks. The default covers all inputs, including 2^32 for log2 and 2^24 for sin. Set SANITIZE=1 for undefined behavior checks on supported compilers.

The [Lean 4.36.0 file](proof/ArithmeticCircuits.lean) proves general arithmetic and Boolean theorems. The [declaration record](receipts/originals.json) includes split products, division with zero divisor, square root, truncated square sums and refutation soundness. The separate C99 checks bind the actual network files to the arithmetic identities or compare their ordered outputs. Lean does not parse the netlists or validate the individual proof files.

For square and multiplier the verifier consumes each partial product and checks the weighted column equations and signed corrections. For hyp it combines the two squares modulo 2^256 before taking the integer square root. The root circuit reads the low pair only through their NOR. For the two input low bits the sum modulo four is 0, 1 or 2, and is zero exactly when both bits are zero. The exported reference cone and the candidate root are compared by a checked refutation. All exceptional rows in the three reference reductions require independent refutations.
