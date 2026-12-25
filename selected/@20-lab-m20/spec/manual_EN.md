# Ceiling at a ratio of 128 to 225

Change scale by a factor of 128 over 225 and recover the smallest covering integer.

## Experiment

Multiply the output by 225 and check that one less would fall short.

Run ./verify.sh in the extracted directory on a POSIX host with an ISO C99 compiler (zero Python required). The number after u gives the unsigned bit width.

## By hand

Input 3 gives target 384. The first covering multiple of 225 is 450, so the result is 2.

## Conditions

Inputs are nonnegative. Use exact integer products as the reference.

## Limits

Arbitrary scales and real limits are outside the exercise.

## Order and width

R65_cut → lesson_r65_cut(x u64, step u64) → u64

R65_recover → lesson_r65_recover(x u64) → u64

## Scope of replay

This independent worksheet compares C generated from an archived reference, the C99 exercise and Python integers on the inputs counted below. Rows are distinct within each function. Local replay compares the last two on a separate finite sample. The proof folder contains the original Lean sources. The file receipts/originals.json identifies both Lean 4.36 image checks. These proofs do not establish universal equivalence of the exercise code.

R65_cut   ·   4637   ·   SchurClock.cut

R65_recover   ·   69648   ·   SchurClock.recover
