# Syndrome classes and real-time likelihood decisions

**Copull** · Natsuki Yamaguchi · [Project](https://copull.ai) · [Proofs](https://github.com/copull-ai/proofs)

A memory experiment reports detector events and asks for a prediction of logical flips. Several physical patterns can give exactly the same observation. This package isolates three questions. When is recovery from one fault possible? How much error survives any decision rule? Can a fixed-width computation prefer a whole class even when every one of its members loses individually?

## Reproduce the checks

Run `make check` from this directory. It verifies the file manifest, builds the scalar and certifier, checks the object for external symbols, runs 2,229,312 scalar decisions and checks 18 pairs of numerical files. A C99 compiler, the standard math library, make, nm and sha256sum suffice on a Linux host. To use a separate build directory, append `OUT=/path/to/build`. The shipped object targets x86-64. The sources can be rebuilt on a different architecture.

| Command | Scope |
| --- | --- |
| `make examples` | All original columns, both binary ranks, both peak widths, witnesses, group masses and selected posterior sums |
| `make readout` | Larger readout calculation with a fixed cutoff for each model, up to 55 million subsets per table |
| `make census` | All distinct fault sets of sizes one through four, using full detector comparisons. This is the slowest check. |
| `make lean` | Local compilation with Lean 4.36.0, including generation of a new C translation unit |
| `make object` | A fresh freestanding scalar build, undefined-symbol check and the independent decision tests |

The full census and readout calculations are separate so a short check can run on a small machine. The largest readout table needs about 750 MiB. The formal verification record is already included. Local recompilation does not create that record.

## Formal scope

The source [QldpcCosetRealtimeDecoder.lean](proof/QldpcCosetRealtimeDecoder.lean) has SHA-256 `37dad2790c21bbd199b228ac8de832394217a5867ef56ab84ba46dd3523a0730`. It has no imports and one initial option. The [formal receipt](receipts/verify.txt) and [trace](receipts/trace.txt) record Lean 4.36.0, replay against a previously checked initial environment, a strict ledger over all 62 module constants including generated declarations, and the independent kernel check over 484 reachable declarations. The axiom sets are empty in those scopes. All six gates passed. The source scored [95.36 out of 100](receipts/elegance.json).

The formal checker counted 37 public entries. The separate retained build, named `Pruned`, counted 35 declared theorems and inspected a closure of 483 declarations. These are counts from different readers. The digest of the Lean text is identical. The [retained record](receipts/retained.json) identifies the translation unit used for scalar extraction.

| Layer | Result |
| --- | --- |
| M1 | `fiber` identifies an observation class by a kernel difference. `fixed` characterizes neutral updates for a pointwise binary linear map. |
| M2 | `single_fault_iff` gives necessary and sufficient conditions on a finite list with decidable syndrome equality. `sharp_pair` shows how to attain the two-pattern lower bound with side information. |
| M3 | `history_iff` works from any initial pattern, at all natural times, for every sequence of updates. |
| M4 | `aggregate` proves a strict reversal with two distinct paths. `odds_iff` cancels common positive factors in the comparison of two sums. `hidden_pair_bound` and `weighted_floor` bound the loss of any detector-based guess. |
| M5 | `vote` is the only unsigned scalar entry. `vote_code` fixes its implementation by definitional equality. |
| M6 | `vote_exact` identifies the result with a natural-number specification on every input word. `pack_injective` recovers the individual coordinates. |
| M7 | `live_vote` applies the trajectory advantage and word theorem together at every step satisfying the stated margin, distinctness, key and representability conditions. |

The theorems work with integer masses in a common unit. Comparing products of exact odds avoids rounding logarithms. An observation can identify a logical class without identifying a fault pattern. When weighting a list of pairs, disjointness and a common probability normalization are the caller's obligations. The C computations check concrete finite instances. The formal source does not prove optimality or speed of a full competition decoder.

## Scalar contract

The function `l_CosetMemory_vote(a,b,c,d,target,p,q,rival)` takes eight unsigned 64-bit arguments. It computes a key with four 16-bit digits, least significant first, and compares two compatible path masses against one rival mass. The caller establishes compatibility of the logical labels. The kernel itself only compares the supplied detector key.

| Result | Meaning, in order of precedence |
| --- | --- |
| 3 | Any lane exceeds 65,535 or either summand exceeds 9,223,372,036,854,775,807 |
| 2 | The packed key differs from the target |
| 1 | The sum of both path masses strictly exceeds the rival |
| 0 | A tie or a smaller sum |

The fourth lane, the intermediate key and the sum all fit in 64 bits once the guards pass. There are four output meanings, two useful bits and no reserved status. The ABI returns a full word. Calls carry no state. The compiler lowered multiplication by 65,536 to shifts by 16. The [exported function](c99/qldpc_coset_realtime_scalar.c) matches the saved compiler output byte for byte. Its short external preamble supplies unsigned primitives and locally permits the compiler's unused entry label. The label is retained. The object was compared before and after the warning directive and was identical. See [byte offsets and hashes](receipts/scalar-slice.json) and [port widths](receipts/ports.json).

## Finite evidence

The numerical inputs are derived from the [Decoder Challenge](https://github.com/unitaryfoundation/decoder-challenge/tree/0e3cfef93d76336ca5e23712e50be3da2428391f) suite 0.2.0 and its pinned [circuit revision](https://github.com/unitaryfoundation/qldpc-challenge/tree/37ec41ae428ec91c8540c14d4b4b8aaad6dbb69b). Original mechanism order and decimal priors are retained. The [format and mathematics](spec/FORMAT.md) describe the side information, integer arithmetic and independent summations. The [test records](receipts/controls.json) include malformed inputs and an independent exhaustive comparison of small matrices. All five C sources scored [100 out of 100](receipts/c99.txt).

The applicable terms for the proof and accompanying verification code are in [LICENSE](../../LICENSE). The competition entries are maintained separately.
