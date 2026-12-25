# Aggregating parity flags

Combine evenness flags by conjunction and keep the larger value separately.

## Experiment

Choose two numbers and derive the flags from their low bits.

Run ./verify.sh in the extracted directory on a POSIX host with an ISO C99 compiler (zero Python required). The number after u gives the unsigned bit width.

## By hand

For 8 and 9 the evenness conjunction is 0 and the maximum is 9.

## Conditions

Supply 1 for true and 0 for false.

## Limits

A maximum alone does not determine the least common multiple.

## Order and width

C66_lcmBothWord → lesson_c66_lcmBothWord(old u64, flag u64) → u64

C66_lcmEvenWord → lesson_c66_lcmEvenWord(value u64) → u64

C66_lcmUpperWord → lesson_c66_lcmUpperWord(left u64, right u64) → u64

## Scope of replay

This independent worksheet compares C generated from an archived reference, the C99 exercise and Python integers on the inputs counted below. Rows are distinct within each function. Local replay compares the last two on a separate finite sample. The proof folder contains the original Lean sources. The file receipts/originals.json identifies both Lean 4.36 image checks. These proofs do not establish universal equivalence of the exercise code.

C66_lcmBothWord   ·   4637   ·   LcmMonitor.lcmBothWord

C66_lcmEvenWord   ·   69648   ·   LcmMonitor.lcmEvenWord

C66_lcmUpperWord   ·   4637   ·   LcmMonitor.lcmUpperWord
