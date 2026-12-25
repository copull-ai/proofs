# One step below a ceiling

Clamp a value and test whether a unit advance would stay strictly below a ceiling.

## Experiment

Hold the ceiling fixed and compare the last two values below it.

Run ./verify.sh in the extracted directory on a POSIX host with an ISO C99 compiler (zero Python required). The number after u gives the unsigned bit width.

## By hand

A ceiling of 9 admits 7 and stops 8.

## Conditions

Use nonnegative integers and a strict upper test.

## Limits

Reaching the ceiling does not pass the strict test.

## Order and width

R71_clamp → lesson_r71_clamp(value u64, limit u64) → u64

R71_direct → lesson_r71_direct(n u64, ceiling u64) → u64

## Scope of replay

This independent worksheet compares C generated from an archived reference, the C99 exercise and Python integers on the inputs counted below. Rows are distinct within each function. Local replay compares the last two on a separate finite sample. The proof folder contains the original Lean sources. The file receipts/originals.json identifies both Lean 4.36 image checks. These proofs do not establish universal equivalence of the exercise code.

R71_clamp   ·   4637   ·   Erdos493.Layout.clamp

R71_direct   ·   4637   ·   Erdos493.Layout.direct
