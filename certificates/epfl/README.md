# EPFL circuits and ten exact LUT-6 minima

[Natsuki Yamaguchi, Copull](https://copull.ai)

## Circuit results

| File in `circuits/` | Size | Levels | Verification scope |
|---|---:|---:|---|
| `cavlc_size_2027.blif` | 42 LUT6 | 5 | All 1,024 inputs and 11 outputs |
| `voter.v` | 2,964 MAJ3 | 25 | Strict majority of 1,001 inputs |
| `square_size_2027.blif` | 1,752 LUT6 | 115 | Unsigned 64-bit square with 128 outputs |

These are candidate size results. No size-optimality claim is made for these three circuits. The square saves one LUT and costs one level relative to [PR 157](https://github.com/lsils/benchmarks/pull/157). A constant and a wire account for the two additional nodes in ABC's square count. The voter count excludes the output assignment. ABC counts it as one extra node and level.

## Exact minima

The model allows acyclic single-output Boolean LUTs with at most six inputs. Constants, wires, fan-out and inversion are free. Earlier outputs may be reused. Size and depth are separate objectives. A dash indicates no claim.

| Benchmark | Minimum LUTs | Minimum levels | Matching circuits in LUTs / levels |
|---|---:|---:|---|
| ctrl | 25 | 2 | 25 / 2 |
| adder | 129 | 4 | 129 / 126 and 418 / 4 |
| dec | 258 | 2 | 258 / 2 |
| int2float | — | 2 | 23 / 2 |
| cavlc | — | 2 | 47 / 2 |
| i2c | — | 2 | 210 / 2 |
| router | — | 3 | 25 / 3 |

## Files and scope

[SHA256SUMS](SHA256SUMS) covers every file here except the list itself, including the scope and receipt records. The repository manifest also covers this list.

- [proof/](proof/) contains six Lean 4.36.0 sources. `Cavlc` proves equality of two Boolean models. `Vote` proves the majority threshold. `SquarePatch` proves seven local equalities and recursive preservation. `LowerBounds` proves two size and seven depth bounds. `Corner` proves the decoder optimum. `Decoder` checks a separate 260-LUT model.
- [formal/](formal/) and [review/](review/) contain C99 checks. [reference/](reference/) and [proofs/](proofs/) supply reference circuits and certificates. File parsing, circuit correspondence, C execution, validation of clause hints and ABC comparisons are outside the Lean proofs.
- Voter equivalence uses separately checked weight bounds and a checked refutation. Direct ABC comparison with the original voter BLIF timed out. The square check relies on ABC for comparisons with the parent and the supplied arithmetic reference.

## Independent checks

From this directory, with Lean 4.36.0, a C99 compiler and Berkeley ABC on PATH, run

```
for file in proof/*.lean; do lean "$file" || exit 1; done
sh verify.sh
sh verify.sh --ubsan
ABC=abc sh verify.sh --full
```

The default run checks 21 RUP refutations with ordered positive clause hints, two satisfying assignments, ten negative tests and 65,536 inputs to the square block. The full run checks all 4,294,967,296 block inputs and requires four positive `cec` verdicts.

## License and credits

[MIT](LICENSE) covers Copull contributions. The [EPFL benchmark suite](https://github.com/lsils/benchmarks/tree/82d8cc6910419298e713a46644ed59fd3df53038), its original tables and the referenced LUT mappings carry the [upstream MIT notice](LICENSE.epfl).

- CAVLC builds on [Kaiyan Chang](https://github.com/changkaiyan/benchmarks/blob/303d68d7c04f414b40c3005d91c93d34b1b65aa3/best_results/size/cavlc_size_2027.blif), [Nahum Ochoa](https://github.com/lsils/benchmarks/pull/146), F.-X. Reichl and F. Slivovsky. The two-level witness is from [ChenYin31](https://github.com/ChenYin31/benchmarks/blob/da91f4146d5e60c1d7252fb30429451fb5232d01/best_results/depth/cavlc_depth_2027.blif).
- The independent voter check credits [John Tripodo](https://github.com/lsils/benchmarks-mig/pull/3). The decoder matches [Kevin Alexander](https://github.com/lsils/benchmarks/pull/42).
- The adder and I²C depth witnesses come from [Alexandra Perebikovsky / Kvanta](https://github.com/michielkosters/benchmarks/tree/efff957861ded0ac5f3881a0e01d6da0876b29e7/best_results/depth), with earlier I²C work by [Anthony Flowers](https://github.com/lsils/benchmarks/pull/138).
- Square credits [Chad Barb and predecessors](https://github.com/chadlyb/benchmarks/blob/b0979cd591668efa5b2e3dc7618317f80518c298/best_results/size/square_size_2027.blif), [lmtlssss](https://github.com/lmtlssss/benchmarks/blob/28b634d9af64583fd72ccc23d3bffd8faf414889/best_results/size/square_size_2027.blif) and the numerical reference in `colonytech/speedrunpapi` (revision `22fcb766f1d9cf5e93c316f08b12e07b7154ffb5`, `hardware/epfl-2027-round3/square-size`). The [31 high port numbers and their use](review/karat.c#L98-L121) are reproduced in the checker.
