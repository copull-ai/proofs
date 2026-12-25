# A 16-bit quotient bound

Compare against a product to test quotient width without forming the quotient.

## Experiment

Test the boundary at 65536 times the divisor and its neighbors.

Run ./verify.sh in the extracted directory on a POSIX host with an ISO C99 compiler (zero Python required). The number after u gives the unsigned bit width.

## By hand

A divisor of 3 admits 196607 and rejects 196608.

## Conditions

The divisor ranges from 1 through 2 to the power 32. The total is nonnegative.

## Limits

Zero and oversized divisors are rejected. The separate product returns only the low word.

## Order and width

S56_fitProduct → lesson_s56_fitProduct(factor u64, digit u64) → u64

S56_validQuot → lesson_s56_validQuot(total u64, divisor u64) → u64

## Scope of replay

This independent worksheet compares C generated from an archived reference, the C99 exercise and Python integers on the inputs counted below. Rows are distinct within each function. Local replay compares the last two on a separate finite sample. The proof folder contains the original Lean sources. The file receipts/originals.json identifies both Lean 4.36 image checks. These proofs do not establish universal equivalence of the exercise code.

S56_fitProduct   ·   4637   ·   PrimeReadout.fitProduct

S56_validQuot   ·   4637   ·   PrimeReadout.validQuot
