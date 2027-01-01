# Retained mass with a capacity allowance

**Copull** · Natsuki Yamaguchi · [Project](https://copull.ai) · [Proofs](https://github.com/copull-ai/proofs)

A pattern may occur at the end of several proposed matches between logical classes. To turn the matches into a lower bound on decoding error, each pattern can spend at most its probability. This package proves a bound on the mass that survives scaling the proposed matches to respect that constraint. It supplies a four-word integer check of a claimed fraction.

[Lean source](proof/DecoderEndpointCapacity.lean) · [Entry points](spec/roots.txt) · [C99 verifier](c99/decoder_endpoint_capacity_cert.c) · [Scalar](c99/decoder_endpoint_capacity_scalar.c) · [Check record](receipts/verify.txt)

## A concrete decision

Set the unit `b = 2^30`. Suppose one match leaves at least a quarter of the unit unused and the mean load from competitors is at most half a unit. The contact parameter is half a unit. The theorem guarantees that at least 7/9 of the attempted mass survives at this endpoint. The largest certified grid value is 835132529. Replacing it by 835132530 fails.

    l_EndpointCapacity_screen(268435456, 536870912, 536870912, 835132529) = 1

At these parameters the fraction 7/9 is sharp. Give one third of the population zero competing load and the other two thirds a load of three quarters of the unit. Their respective retentions are 1 and 2/3. The second endpoint of the match may depend on the very same outside faults. See the two-endpoint rule below.

## From a local budget to a population

All formulas in the [proof](proof/DecoderEndpointCapacity.lean) use nonnegative integers. Finite rational weights can be represented by clearing denominators. For any positive unit b, let c be a lower bound on the unused portion at a site. In a row let l denote lost mass, k retained mass and p the competing load times the row mass. The only local condition is

    l = 0  or  (b l + c k)(l + k) ≤ p k.

For example, write the site's own load as a with a+c ≤ b and the additional load as x. If a+x ≤ b there is no loss. Otherwise let a+x = b+e. Scaling by b/(b+e) gives b l = e k. Since e+c ≤ x, the condition holds for p = x(l+k). The theorem `proportional` also allows b l ≤ e k.

Sum any finite prefix. Write L, K and P for the sums of l, k and p, and N = L+K. The theorem `plane_sum` proves, for nonnegative m, q, d with d² ≤ (mb)(mc+q),

    (mb + mc + q + 2d) L ≤ m P + q N.

To see the main inequality, multiply the row condition by m and add q(l+k)k on both sides. The two remaining squares dominate 2d l k. A row with k = 0 and positive l would contradict the local condition. The statement includes the empty stream and zero weights. It applies at every prefix. To use the next step at a particular prefix, check its own budget P ≤ uN.

The target is rN ≤ bK. Two choices give the following tests.

| Regime | Sufficient condition | Parameters (m, q, d) |
| --- | --- | --- |
| t² ≤ bc | r(b+c+2t) + bu ≤ b(b+c+2t) | (1, 0, t) |
| t² ≥ bc and u ≤ c+t | r(b+t) ≤ b² | (b, t²−bc, bt) |

The theorems `line_iff` and `curve_iff` give converses for the unrestricted family of finite rows. For the first take t positive, t² = bc and u ≤ c+t. Put u parts of the population at load c+t and c+t−u parts at zero. For the second take u = c+t and t² ≥ bc. Put the entire population at that load. Both examples attain the respective fraction. This sharpness concerns the stated mean and local constraints. A particular error model may satisfy stronger constraints.

## Two endpoints

Order the common outside patterns by inclusion of active faults. Assume both retention functions f and g take values between 0 and z and are nonincreasing under this order. A common amount w can be taken to be the smaller retention. The proof allows any w such that for each pattern at least one of f and g is at most w.

Starting with one point, `initial` and `insert_bit` establish positive association under adjoining independent binary factors with arbitrary nonnegative integer weights. The sample space and its relation are parameters. This gives

    E[f] E[g] ≤ E[fg] ≤ E[z w].

In `simultaneous` the two one-sided streams represent the same finite mass functional. Each has total mass z times the total weight, and its retained mass equals the weighted sum of its retention function. Two successful word checks with outputs specified by r and s imply

    r s z² ≤ b² E[z w].

This use of the product needs the order and association hypotheses. The claim does not extend to an arbitrary dependence law. It also requires independently justified exposure bounds on each side.

## Word protocol

The [unchanged generated function](c99/decoder_endpoint_capacity_scalar.c) has four `uint64_t` inputs in the order c, t, u, r and one `uint64_t` result. At each call all four values are known. The call has one possible carried state and needs zero carried bits in either direction or under composition. There are two ordinary decisions and one reserved invalid-input code. Two bits suffice for these three outputs, with one two-bit code unassigned. The actual return port uses a full word. [Port checks](receipts/ports.json) compare all five ports. The two local width descriptions, 64-bit arithmetic and 8-bit comparison results, have no external port.

| Code | Meaning |
| --- | --- |
| 2 | c or r exceeds b, t exceeds 2^32−1, or u exceeds c+t |
| 1 | Supported input passing the applicable sufficient test |
| 0 | Supported input failing that test |

The test chooses the linear side at equality. For supported inputs, t² fits in 64 bits, b+c+2t is below 10b and u is below 5b. Even the sum on the linear side is below 15b² < 2^64. Invalid inputs return before the corresponding unsafe operations. `screen_exact` proves the exact integer predicate for every tuple of words. `live` and `simultaneous` link acceptance to the mass inequalities. `sharp_screen` proves necessity on the stated contact cases. Generally, code 0 alone does not disprove a proposed population bound.

The [quote generator](c99/retention.h) sets h to the integer square root of bc. When u ≤ c+h it uses t = h and floors b(b+c+2h−u)/(b+c+2h). Otherwise it uses t = u−c and floors b²/(b+t). The grid makes t² > bc in the latter case. This generator and the endpoint assignment are checked executable calculations. The Lean proof covers the word predicate, the stream implications and the sharp cases. It leaves the construction of the stream and the matching weights to the caller.

## Reproduce the checks

From the package directory on a system with a C99 compiler, Make, GNU binutils and SHA-256 tools, use a fresh output directory.

    make check OUT="$(mktemp -d)"

The check verifies the [manifest](SHA256SUMS), builds the scalar as a freestanding object and links the verifier. It tests the exact rational inequalities, boundary values, [154 limit cases](examples/limits.txt) and the [observed inputs](examples/observations.txt). On x86-64 the compiled freestanding object has one defined global function, 159 bytes of instructions and no unresolved symbols. A 32-byte property note is separate. The [slice record](receipts/scalar-slice.json) gives digests and byte offsets. The wrapper supplies fixed-width primitives and limits the unused-label diagnostic to the verbatim generated function. Both the extracted slice and the public wrapper produced identical instruction bytes with the checking compiler.

The [C99 score](receipts/c99.txt) is 100.0 for each file. The [test log](receipts/test.txt) covers 2,837,016 rational two-point trials, 1,948 sharpness checks and 487,469 comparisons with the scalar. A separate [object test](receipts/scalar-vectors.json) compared 378,561 calls with integer division and checked malformed input rejection. For additional samples the verifier accepts whitespace-separated unsigned decimal groups `id c t u r` on standard input. IDs must be positive and strictly increasing. Both the proposed amount and its successor are checked. The verifier rejects a misreported witness or amount. If t exceeds 2^32−1 the verifier requires both word calls to report 2 and checks the quote directly in C.

## Evidence and limits

The [single final check](receipts/verify.txt) used Lean 4.36.0, `leanchecker` and a separate Rust kernel. The ledger for all 66 module constants, including generated declarations, is empty of axiom dependencies. The external check covered the dependency closure of the public statements with 470 declarations. The retained build has 48 explicit theorems. The final public-entry counter includes two additional generated entries. [Independent inspection](receipts/declarations.json) found no dependency entry points. [Quality review](receipts/elegance.json) gave 95.33 out of 100. [Imported examples](receipts/lean-controls.json) include 16 successful evaluations and 16 changed answers rejected by the type checker.

[Claim map](spec/claims.json) · [Joint dependency check](receipts/joint.json) · [Retained build](receipts/retained.json) · [Timing](receipts/trace.txt) · [License](../../LICENSE)

## Observed endpoint prices

The [source table](examples/sources.txt) records 26 complete runs on 18 detector models. Each run uses a single matching. Eight models receive a second run with a reserved share. Each active endpoint contributes two prices, for the combined and first populations of competitors. Its charge is rounded on a grid with unit 2^30. The sample contains 3,783 of 210,888,664 prices checked during those runs. Of the full set, 71,164,929 use the line and 139,723,735 use the curved branch. The word check admitted 210,716,360 prices and returned a range signal for the remaining 172,304. Direct integer arithmetic checked every amount. Across all prices 0 round down to zero and 0 attain one.

Each source row gives the matching family, model identifier, input digest, global offset, number of prices and counts for the line, curve, range signal, zero and full retention. The last two entries give the maximum scaled mean and number of samples. A local index starts at one. Include every power of two and every multiple of 65,521, counting an index once. The sample identifier is its local index plus the offset. The [example result](receipts/examples.txt) records the total number of samples and calls checked by this standalone program. The sample file suffices to repeat that calculation. Regenerating the full trace also requires the matching data and the optional instrumented build in the accompanying diagnostics.
