# Two consecutive intervals

Classify a time into two half-open intervals or their tail without summing lengths in a word.

## Experiment

Place the clock at each of the two right endpoints.

Run ./verify.sh in the extracted directory on a POSIX host with an ISO C99 compiler (zero Python required). The number after u gives the unsigned bit width.

## By hand

For lengths 3 and 5, time 3 selects the second interval and time 8 is past both.

## Conditions

Lengths are nonnegative and time starts at zero.

## Limits

A zero-length interval has no member.

## Order and width

B49_order64 → lesson_b49_order64(first u64, second u64, t u64) → u64

B49_requested64 → lesson_b49_requested64(first u64, second u64, slot u64) → u64

B50_count64 → lesson_b50_count64(endpoint u64, count u64) → u64

B50_mirror64 → lesson_b50_mirror64(endpoint u64, position u64) → u64

## Scope of replay

This independent worksheet compares C generated from an archived reference, the C99 exercise and Python integers on the inputs counted below. Rows are distinct within each function. Local replay compares the last two on a separate finite sample. The proof folder contains the original Lean sources. The file receipts/originals.json identifies both Lean 4.36 image checks. These proofs do not establish universal equivalence of the exercise code.

B49_order64   ·   5733   ·   Frobenius.Transfer.order64

B49_requested64   ·   5733   ·   Frobenius.Transfer.requested64

B50_count64   ·   4637   ·   Frobenius.Transfer.Gaps.count64

B50_mirror64   ·   4637   ·   Frobenius.Transfer.Gaps.mirror64
