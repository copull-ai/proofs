# Magic-state stabilizer rank

**Natsuki Yamaguchi (Copull)** · [Website](https://copull.ai) · [Proof collection](https://github.com/copull-ai/proofs) · GitHub CYBELYSIA

This package gives an exact-arithmetic proof of $8\le\chi(\mathrm{CS}^{\otimes4})\le9$ and $10\le\chi(\mathrm{CCZ}^{\otimes4})\le16$, using the established three-copy lower theorems. It also checks the first two ranks of both families independently. Read [the proof and verification map](proof/Bounds.md) for all assumptions, including the previous results credited to Yuchen Liu and Dev D. Goyal. The four-copy CCZ result is outside the size limit of the referenced leaderboard.

The central operation is to discard a column by a linear map. A quotient along a dictionary direction loses exactly one rank slot in the existence test. Pauli measurements give a second, one-way test. The opposite outcome must admit a shorter expansion. The size of the remaining off-diagonal entries then determines whether the original expansion is possible.

## Reproduce the checks

On a system with Make, a C99 compiler, GNU binary tools and `sha256sum`, run

```sh
make check
```

This verifies the manifest, rebuilds both arithmetic checks, compares their complete output to the recorded results and tests the freestanding object for unresolved symbols. The build directory defaults to `build/`. Set `BUILD` to use a separate writable directory. Run `make thumb` with an Arm embedded GCC toolchain to build the Cortex-M4 version. The supplied object files target x86-64 and Armv7E-M Thumb respectively. Rebuilding with another compiler may change the objects' bytes.

The optional `make proof` target needs the standard Lean 4.36.0 toolchain. It compiles the sealed source as `Pruned.lean`, the module name used for the retained build, and compares the entire exported definition with the scalar source. The target assumes an installed compiler and uses only its bundled library. The [formal verification receipt](receipts/verify.log) records the separate kernel review. To inspect the proof without building, start with the [62 entry points](receipts/public-theorems.txt) and the [complete ledger](receipts/ledger.txt).

## Which statements are formalized?

[MagicStateStabilizerRank.lean](proof/MagicStateStabilizerRank.lean) is a standalone, import-free development. It uses `Fits D n f` for an expression with $n$ scaled columns. The ray dictionaries contain the zero column for padding. **`Exact D n f` means rank $n+1$**, so `Exact D 1 f` denotes rank two. The formal Gaussian type has signed integer components. The complex interpretation of the checks and the finite-enumeration arguments are given in [Bounds.md](proof/Bounds.md).

| Result | Lean entry points | Scope |
| --- | --- | --- |
| Linear images, quotient lifting and affine restriction | `image_exact`, `exclusion`, `rank_test`, `gaussian_test`, `slice` | Every indicated dictionary and length. The normalized Gaussian quotient uses no division. |
| Single-copy CS and CCZ | `cs_rank`, `ccz_rank` | Exact ranks of the stated Gaussian arrays. |
| Two-copy CS and CCZ | `cs_three`, `ccz_four`, `controlled_pair_test`, `triple_pair_test` | Exact upper identities and necessary and sufficient residual tests. CS uses the integral rescaling by two. |
| Projected exclusions | `postselect`, `filtered_cover`, `cs_pair_screen`, `ccz_pair_screen` | Implications from explicit linearity, image and finite-screen hypotheses. The C program checks the numerical screens. |
| Counts | `layer_sum`, `ray_recurrence`, `small_counts` | Recurrence and its values for the stated branching rule. The C program constructs all arrays by another method. |
| Four copies | `refinement_bound`, `pivot_trace`, `dominant`, `cs_four_lower`, `ccz_four_lower` | Numerical and algebraic implications. Extracting a row from a complex span uses the mathematical argument in Section 4. |
| Six square-root phases | `purity_floor`, `sheet_gap`, `six_copy_screen` | Purity arithmetic and the separating-row argument with an explicit survivor hypothesis. The independent sector search belongs to the six-copy submission. |
| Cubic phases in dimension five | `gram_exclusion`, `five_copy_gap` | Square-completion and norm inequalities. The individual submissions contain the finite matrices and projection tests. |
| Machine arithmetic | `row_equation`, `row_truth`, `accepted`, `all_steps`, `rank_from_word` | Exact agreement at every word input and every finite prefix, with the bridge to rank exclusion. |

The large classification searches and the quantum-mechanical interpretation of the finite tests are outside the Lean kernel claim. In particular, a conditional Lean theorem here can be applied only after its displayed premises have been established. The accompanying rank submissions use standalone exact checkers.

### Checks and evidence

* The [final formal run](receipts/verify.log) covers all 207 module constants, including definitions and generated declarations. Every axiom list is empty. The proof passed `leanchecker`. The independent kernel replay covered 694 declarations in the public theorem closure. [Counts and digests](receipts/verification.json) distinguish the 97 theorem declarations in the retained ledger, 116 public entries reported by the native review and 62 selected interface theorems.
* [Source quality](receipts/elegance.json) was 95.45 out of 100 on the same source and entry points. [Dependency analysis](receipts/dependencies.json) found no missing roots, unreachable user declarations or unused hypotheses. [Seven controls](receipts/controls.json) were accepted and six altered equalities failed by type mismatch. The grade includes compile time and can vary by machine.
* The [C99 checker](c99/magic_state_stabilizer_rank_cert.c) regenerates 6, 60, 1080 and 36720 rays. It checks quotient collisions, eigenlabels, identities, all 510 signed CS and 7840 cross-block CCZ outcomes used for the pair tests, local contraction data and row bounds. It also checks the final purity and row arithmetic for six sites. See the [complete output](receipts/exact.log).
* All three C files scored [100 out of 100](receipts/c99-grade.log). Replays with undefined-behavior checks enabled agreed with the two recorded output files.

## The scalar interface

```c
uint64_t l_MagicRank_rowStatus(uint64_t d, uint64_t k, uint64_t b);
```

Use the same scale for the diagonal lower bound $d$ and the off-diagonal magnitude bound $\sqrt b$. Here $k$ counts the other columns. The result is 2 if any input is at least 65536. Otherwise it is 1 exactly when $k^2 b < d^2$, and 0 in all other cases, including equality. A zero result leaves the test inconclusive. The valid products are strictly below $2^{48}$. Arguments and result use 64-bit words. There is no state carried from one call to the next.

The [scalar file](c99/magic_state_stabilizer_rank_scalar.c) contains the original 1033-byte function definition with its emitted signature, two unsigned C99 primitives and a declaration preamble. Its [extraction receipt](receipts/scalar.json) binds it to the full generated C. An [independent tester](c99/test_scalar.c) uses a division-based integer formula. It checked [2,696,236 inputs](receipts/scalar-test.log). Both [object files](receipts/objects.log) have no undefined symbols or writable data. The [additional Thumb checks](receipts/portability.json) are emulator tests, with no hardware timing claim.

## Attribution and use

See [CITATION.cff](CITATION.cff) for citation details and [the evaluation license](LICENSES/LicenseRef-NatsukiYamaguchi-Academic-NC-1.0.txt) for terms. No patent license is granted. The manifest covers every distributed file except itself. The package is independent of the upstream repository at run time.
