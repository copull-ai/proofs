# How much amplitude information can a depth budget buy?

**Copull** · Natsuki Yamaguchi · [Project](https://copull.ai) · [Proofs](https://github.com/copull-ai/proofs)

At Grover depth $n$, a noiseless shot hits with probability $\cos^2((2n+1)\theta)$ for amplitude $a=\sin\theta$. It costs $\max(1,n)$ queries. The deepest allowed shot gives the most local information per query. Repeating that one shot can still leave different amplitudes with exactly the same observation law.

This certificate separates three questions. How large can the Fisher information be? Which probes identify a phase when each may reflect it? How often must even a biased estimator miss a specified radius? It includes an exact check of the integer evidence at the four [csAE scales](https://github.com/unitaryfoundation/csAE/tree/7ff70edfc8fb673dcd5f7f833b2ddb84d8b432c2).

## A concrete consequence

The first single-round design in each file fixes its total cost $Q$. For a uniform amplitude on $[0.1,0.9]$, the following are **lower bounds** for any estimator using that design. Here $\varepsilon_{95}$ is the population 95th percentile of the absolute error. All displayed decimals in this table are exact.

| Depth cap | $Q$ | Fisher weight $W$ | $\varepsilon_{95}$ at least | $Q\varepsilon_{95}$ at least |
| ---: | ---: | ---: | ---: | ---: |
| 125 | 1,074 | 272,136 | 0.0011984 | 1.2870816 |
| 260 | 2,269 | 1,224,099 | 0.0005669 | 1.2862961 |
| 540 | 4,677 | 5,068,612 | 0.00027835 | 1.30184295 |
| 1,000 | 8,084 | 16,173,073 | 0.00015535 | 1.2558494 |

For example, the [first record](examples/bounds_125.txt) proves that the probability of error at least $23968/20000000$ is at least $3355771895424/67108864000000$, strictly above 5%. The evidence concerns population laws. A finite sample quantile can fluctuate across this bound.

The other records include four-round, fixed-budget and variable-cost designs, plus thirteen budget ceilings per scale. With early stopping, a ceiling $B$ gives a radius bound. To bound a score that uses the **mean** cost, multiply the radius by the actual mean cost or an independently proved lower bound on it. The field scaled by $B$ directly applies to a fixed bill equal to $B$.

## Reproduce the checks

From the certificate directory run `make check`. The host checks use GNU Make, a C99 compiler with exact 8-, 32- and 64-bit unsigned types, GNU binutils, awk and standard Linux tools including `sha256sum`. Use `OUT=/path/to/build` to put all products outside this directory. Use a fresh output directory when changing compiler flags.

| Target | What it checks |
| --- | --- |
| `make examples` | 72 information bounds, 144 prior averages, 432 quantile witnesses, 8 exact binary tests and 60 word round trips |
| `make risk` | 144 uniform-prior mean square risk bounds that also apply to biased estimators |
| `make object` | Freestanding scalar, just one exported entry, no undefined symbols, 3,291,856 independent comparisons |
| `make finite` | Modular rotations, all nonempty subsets of 15 odd degrees, small decision problems, state counts and budget exchanges |
| `make negative` | 47 malformed examples with expected diagnostic messages |
| `make tokens` | Optional exhaustive sweep changing one token at a time in the four files |
| `make sanitize` | Optional rebuild with undefined behavior checks |
| `make cortex-m4` | Optional freestanding cross build with `arm-none-eabi-gcc` |
| `make slice GENERATED=/path/to/Pruned.c` | Check the translation unit hash and compare the extracted function byte for byte |
| `make lean` | Optional local compilation with Lean 4.36.0 followed by the slice check |

The first five targets and the file manifest are included in `make check`. Local compilation does not issue a formal verification receipt. See the [mathematical and file specification](spec/FORMAT.md) for the numerical arguments, input limits and exact rounding rules.

## What was proved

The self-contained [Lean 4.36.0 source](proof/QaeChebyshevFisherLowerBound.lean) starts with one option and has no explicit imports. Its SHA-256 is `cfff819bf02a4f94914257c9b751eecc3432bbd7ecdfd03cea83dc6bfb44b196`. The namespace is `Qae`. The [claims](spec/claims.json) identify the formal entry points.

| Layer | Content |
| --- | --- |
| M1 | `Circle.chebyshev` and `Circle.tangent` give the rotation recurrence and formal derivative over a commutative ring. `Circle.fisher_identity` clears the Bernoulli denominator. `Circle.fisher_sum` and `Circle.cramer_rao` prove the joint second moment and a determinant identity on two full histories. `Circle.adaptive_fisher` permits stopping at any node of a regular finite tree. |
| M2 | `cap_iff` gives the exact quantifiers for the depth guarantee. `outside` and `mixed_boundary` show why they matter. `translation_iff` characterizes common modular shifts. `folded_family_iff` classifies independent signs by a cover using two proper divisibility classes. |
| M3 | `Circle.accumulated` handles arbitrary schedules and incoming registers. `binary_optimum` gives the optimal finite test. `two_point` and `shifted_bound` control all estimates and all prior-weighted pairs on a lattice. |
| M4 | `trajectory` proves the inequality and its equality cases at every prefix. `shot_extrema` concentrates the bill for both the weight and a clipped product. `ziv_zakai` and `certified_tail` bound the absolute-error tail after filling valleys. |
| M5 | `stamp` is the only scalar entry. `stamp_code` fixes its guards and four-digit result by definitional equality. |
| M6 | `stamp_exact` covers every ten-word input. `accepted_iff`, `decode_word` and `quotient_read` specify rejection and recovery, including the omitted high digit. |
| M7 | `recorded_information` issues a word for a capped history with a representable bill and active coprime probes. Every matching reading recovers its accounting and the cleared Fisher identity for any later choice of ring and unit vector. |

[Strict inspection of the proof term](receipts/connection.json) found both the trajectory and the all-word theorem in the derivation of each of the seven proposition components. The issued record depends on the schedule. The full cleared denominator still uses that schedule and the chosen unit vector.

The formal scope is algebra, natural-number sums, modular phases, finite tests and machine arithmetic. The passage to real trigonometry, differentiation, continuous uniform priors and the integration-by-parts bound is given separately in the [specification](spec/FORMAT.md). The C99 programs recompute explicit integer consequences. Neither the finite experiments nor the scores establish an optimal competition algorithm.

## Two useful distinctions

* For a depth cap $M\ge1$, the inequality $MW\le (2M+1)^2Q$ holds uniformly for all schedules allowed by a cap $K$ exactly when $K\le M$. Equality from an empty account requires every positive-multiplicity depth to equal $M$. A single mixed account can conceal an over-cap shot.
* Degrees 3 and 5 are coprime, yet the squared probabilities coincide at $\pi/15$ and $4\pi/15$. Coprimality resolves a common translation. Depth zero resolves the remaining signs on the half circle at a cost of one query. This gives identifiability of the law. Statistical error after finitely many shots can still be large.

## The machine record

`l_Qae_stamp(m,q,b,h,c,gap,i,j,u,v)` checks unsigned arithmetic using base 65,536. It rejects with zero. With the cap and the two anchor depths known, a nonzero key stores $Q$, the low weight digit, a margin interval and a coefficient. The conservation equation and the coefficient equation uniquely restore the remaining fields. The caller supplies the history, the active depths and any separate sign anchor. The [certifier](c99/qae_chebyshev_fisher_cert.c) checks these on the examples.

The [C function](c99/qae_chebyshev_fisher_scalar.c) contains all 4,553 bytes of the emitted body including its entry label. The compiler lowered multiplications by powers of two to shifts. Only unsigned primitives and a local warning directive surround the function. [Slice offsets](receipts/scalar-slice.json), [word widths](receipts/ports.json) and [object measurements](receipts/object.json) make this reproducible. The x86-64 build uses 244 bytes of code and the Cortex-M4 size build uses 438. Both objects have zero undefined symbols. Cortex-M0 needs a multiplication helper. Emulator checks make no hardware timing claim.

## Verification record

The [final check](receipts/verify.txt) and [trace](receipts/trace.txt) cover replay with `leanchecker`, a strict ledger for all 284 module constants including generated declarations, and an independent external kernel replay of 727 declarations in the public theorem closure. Both audited axiom sets are empty. All six gates passed with [51 roots](spec/roots.txt) and a [97.25/100 score](receipts/elegance.json). The final reader counts 199 elaborated public theorem entries. The [retained build](receipts/retained.json) counts 184 declared theorems and a 724-declaration replay closure on the same source digest. The two readers use different entry sets.

All four C files scored [100/100](receipts/c99.txt). The [control records](receipts/controls.json) include malformed witnesses and paired Lean examples checked against the retained module. The [token sweep](receipts/token-tests.json) reports every tested position by file and rejection class.

The license identifier is `LicenseRef-NatsukiYamaguchi-Academic-NC-1.0`. See the [repository license](https://github.com/copull-ai/proofs/blob/main/LICENSE) and the [source notice](proof/QaeChebyshevFisherLowerBound.lean.license).
