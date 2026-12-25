# A span test without a square root

Test whether the next square exceeds a limit, even if the square is too wide for a word.

## Experiment

Hold the radius fixed while crossing a perfect square.

Run ./verify.sh in the extracted directory on a POSIX host with an ISO C99 compiler (zero Python required). The number after u gives the unsigned bit width.

## By hand

Candidate 3 has next square 16. The test passes at 15 and fails at 16.

## Conditions

The bound exceeds one and the candidate is below it.

## Limits

A lower square test is separate. This test alone does not determine the integer root.

## Order and width

C59_wilsonAdvanceWord → lesson_c59_wilsonAdvanceWord(carry u64) → u64

C59_wilsonCursorWord → lesson_c59_wilsonCursorWord(bound u64, cursor u64) → u64

C60_rootSpanWord → lesson_c60_rootSpanWord(bound u64, radius u64) → u64

## Scope of replay

This independent worksheet compares C generated from an archived reference, the C99 exercise and Python integers on the inputs counted below. Rows are distinct within each function. Local replay compares the last two on a separate finite sample. The proof folder contains the original Lean sources. The file receipts/originals.json identifies both Lean 4.36 image checks. These proofs do not establish universal equivalence of the exercise code.

C59_wilsonAdvanceWord   ·   69648   ·   WilsonWords.wilsonAdvanceWord

C59_wilsonCursorWord   ·   4637   ·   WilsonWords.wilsonCursorWord

C60_rootSpanWord   ·   4637   ·   WilsonWords.rootSpanWord
