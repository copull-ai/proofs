# Positive increments with three observations

Clip decreases to zero and detect three simultaneous positive observations.

## Experiment

Form three successive rises and set the middle one to zero.

Run ./verify.sh in the extracted directory on a POSIX host with an ISO C99 compiler (zero Python required). The number after u gives the unsigned bit width.

## By hand

Samples 3, 6, 6, 8 give rises 3, 0, 2. The joint test fails.

## Conditions

Compare before subtracting. Observations must be nonnegative.

## Limits

The aggregate does not recover the series or the loss.

## Order and width

B56_rise64 → lesson_b56_rise64(before u64, after u64) → u64

B56_triple64 → lesson_b56_triple64(a u64, b u64, c u64) → u64

## Scope of replay

This independent worksheet compares C generated from an archived reference, the C99 exercise and Python integers on the inputs counted below. Rows are distinct within each function. Local replay compares the last two on a separate finite sample. The proof folder contains the original Lean sources. The file receipts/originals.json identifies both Lean 4.36 image checks. These proofs do not establish universal equivalence of the exercise code.

B56_rise64   ·   4637   ·   PulseTriples.rise64

B56_triple64   ·   5733   ·   PulseTriples.triple64
