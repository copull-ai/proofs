# A strict threshold on gains

Signal only a positive gain strictly above its limit.

## Experiment

Probe just below, on and just above the threshold.

Run ./verify.sh in the extracted directory on a POSIX host with an ISO C99 compiler (zero Python required). The number after u gives the unsigned bit width.

## By hand

From 3 to 8, the gain equals the limit 5. An endpoint of 9 triggers the signal.

## Conditions

Use nonnegative endpoints on one scale.

## Limits

Rollover and intermediate changes are outside the observation.

## Order and width

B57_received64 → lesson_b57_received64(initial u64, final u64) → u64

B57_surpass64 → lesson_b57_surpass64(initial u64, final u64, limit u64) → u64

## Scope of replay

This independent worksheet compares C generated from an archived reference, the C99 exercise and Python integers on the inputs counted below. Rows are distinct within each function. Local replay compares the last two on a separate finite sample. The proof folder contains the original Lean sources. The file receipts/originals.json identifies both Lean 4.36 image checks. These proofs do not establish universal equivalence of the exercise code.

B57_received64   ·   4637   ·   PrimeLedger.received64

B57_surpass64   ·   5733   ·   PrimeLedger.surpass64
