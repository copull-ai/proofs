# Finite checks and interpretation

Copull · Natsuki Yamaguchi · https://copull.ai · https://github.com/copull-ai/proofs

All indices are zero-based. Text fields are separated by white space. Within a mask the bit of weight one is coordinate zero. Integer comparison decides all exact likelihood claims. Floating-point log sums are a separate cross-check.

## Fault matrix

A `.dat` file begins with the number of mechanisms M, detectors D and logical bits K. The next M rows give a logical mask, a decimal probability, the number of detection events in the column, and their sorted indices. Components of one mechanism contribute by parity. Repeated columns retain separate independent priors.

Write H for the detector matrix and L for the logical matrix. A pattern e has syndrome He and label Le, both over the binary field. For a fixed syndrome the mass of label o is the sum of all pattern probabilities with He equal to that syndrome **and** Le equal to o. Removing the label constraint gives the total syndrome probability. The maximum a posteriori decision chooses a largest label mass. Its loss over the bucket is the total minus that largest mass.

A prefix at cut t may be continued to a fixed target exactly when its syndrome lies in the translate of the suffix span. If the target is reachable, the number of viable, distinguishable partial sums is two to the power

    rank(first t columns) + rank(remaining columns) - rank(all columns).

The intersection gives this dimension. A continuation to the target distinguishes different partial sums, and identical partial sums have identical continuations. The same calculation applies with the logical rows appended. Reversing the entire column order reflects this profile. These are counts of live states in a fixed-order exact computation. A permanent rejection state, when needed, is additional.

## Conditional witness

A `.case` file starts with format version 1 followed by M, D, K, number of distinct detector columns, rank H, rank of the stacked matrix, and the two peak dimensions above. One integer gives the number of groups. Each group consists of the following fields in order.

1. Number of centers d, nonzero logical mask g, restricted detector rank, number of posterior checks.
2. One row per center. A zero flag precedes the center index when it has no replacement. A one flag precedes the center and two other indices a, b when the center equals their sum under both H and L.
3. Product of all reduced probability denominators in this group. A separate flag selects the group for the final sum.
4. Number of observation classes and number tied by either decision. The next three integers are the loss of the class decision, the loss from choosing the largest individual pattern, and the total mass of classes where the two strict comparisons have opposite signs. All use the group denominator. A tie chooses orientation zero.
5. For each posterior check, give a mask y, a mask r, the syndrome weight and the detector indices. Two rows then give the logical mask, total numerator and largest pattern numerator, first for y and then for its complement.

The last three integers in the file give the dimension k of the selected logical span, the loss numerator and its denominator. That denominator is two to the power k times the product of the selected group denominators.

### Why these are exact subproblems

All groups use disjoint mechanism indices. Reveal all unselected mechanisms and the individual syndrome of each selected group. The original observation can be reconstructed from this information. A decoder with this extra information can always imitate one using the original observation alone.

The center sum has syndrome zero and label g. Each replacement gives a neutral triple. These independent differences span the restricted kernel because the checked rank gives exactly one free bit plus one per replacement. For a replacement cell let r be the parity of the two extra bits and let y be the sum of the center bit and the first extra bit, modulo two. With P denoting an individual bit probability, the cell mass is

    W(y,r) = P_i(y) P_a(0) P_b(r) + P_i(1-y) P_a(1) P_b(1-r).

Without a replacement the cell mass is P_i(y). The possible orientations are the vector y and its complement. Choose y with top bit zero as representative. For each orientation multiply the cell masses. For a point decision replace each cell sum by its larger term before multiplying. The sum of both orientations over all representatives and r equals the entire group denominator. The certifier checks this equality and the selected detector and logical masks.

Within each observed group orient by the larger class. The conditional remaining flip probability lies between zero and one half. These flips are independent conditional on the separate observations. For any binary character of the logical span, its expectation on the residual sum is a product of nonnegative factors. Fourier inversion therefore attains a maximum at the zero vector, even in a tie. The same choice remains optimal after averaging over observations. For group loss numerator b and denominator D, the character numerator is D when the character is positive on g and D minus twice b otherwise. Summing products of these numerators over the characters gives the success numerator. Subtract it from the joint denominator for the loss. The reference construction instead propagated a probability table by direct binary convolution. The two integers must coincide.

## Readout tables

The `.txt` input begins with the number of positions n, the maximum subset size w and the number of rate vectors. Each of the n rows gives a compressed detector mask, a logical mask and one integer per rate vector. This integer is the floor of 2^64 times p/(1-p). The first vector describes final measurement flips. Later vectors describe disjoint sets of model columns with the same parity relations. Identical columns use their independent odd-parity probability once. A duplicated position then receives zero. The choice of detector coordinates and the derivation of the rate vectors are external inputs to this finite check.

The program enumerates every support of size at most w. For each support start at 2^60 and multiply by the selected scaled odds in descending index order, discarding the low 64 bits after each multiplication. The resulting integer, multiplied by the no-fault probability and divided by 2^60, is a lower estimate of the support probability. All sums check for overflow. Within each syndrome let T be the sum of these integers, A the largest logical class, and B the class selected by a largest pattern, with ties in favor of a larger class. Each result triple accumulates

    T - A,    min(T - A, floor(T/2)),    A - B.

The first gives a lower bound after normalization. Increasing any class mass cannot decrease the sum of the other classes after discarding a largest class. The second gives the mass on one side of disjoint equal-mass pairs of different labels. If one class dominates, pair each minority with it. Otherwise place classes consecutively on a circle and pair opposite points. Splitting probability mass is allowed. The third is a diagnostic of the truncated table. The witness field is the weight of an observed difference with nonzero label and vanishing syndrome. It need not minimize over untested differences.

For independent vectors with normalized second sums b_j, reveal the pair containing the error in each vector, or the exact error outside those pairs. If any pair is present, one fair binary choice between distinct labels alone forces at least one half error. The combined lower bound is half of one minus the product of (1 - 2 b_j). The first vector describes a separate physical experiment and is never combined with the other vectors.

## Distinct short cycles

The census reads the flat fault list emitted by `to_model.awk`. Equalities always compare the entire detector pattern. A short signature only determines which comparisons to try. Sets of size one and two are checked directly. For size three append an empty index. For size four use the four indices themselves. Each vanishing sum of four distinct indices has exactly three partitions into two pairs with equal sums. The counts distinguish zero and nonzero logical masks. Setting all faults outside the chosen set to zero is independent of the counting argument.
