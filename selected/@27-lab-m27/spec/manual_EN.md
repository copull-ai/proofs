# Testing a single high-word increment

Compare a proposed high half with a word split into two 32-bit halves.

## Experiment

Hold the high half fixed and compare the decisions at both extremes of the low half.

Run ./verify.sh in the extracted directory on a POSIX host with an ISO C99 compiler (zero Python required). The number after u gives the unsigned bit width.

## By hand

For high half 3 an increment of 1 from 2 passes. An increment of 2 leaves the value at 2.

## Conditions

The high-half interpretation requires the candidate sum to fit 32 bits.

## Limits

The caller supplies the order of the candidate increments.

## Order and width

C58_pellScaleWord → lesson_c58_pellScaleWord(x u64, factor u64) → u64

C58_pellStepWord → lesson_c58_pellStepWord(x u64, prior u64, increment u64) → u64

## Scope of replay

This independent worksheet compares C generated from an archived reference, the C99 exercise and Python integers on the inputs counted below. Rows are distinct within each function. Local replay compares the last two on a separate finite sample. The proof folder contains the original Lean sources. The file receipts/originals.json identifies both Lean 4.36 image checks. These proofs do not establish universal equivalence of the exercise code.

C58_pellScaleWord   ·   4637   ·   PellReserve.pellScaleWord

C58_pellStepWord   ·   5733   ·   PellReserve.pellStepWord
