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

The counts below come from the archived comparison of generated C, the C99 exercise and an integer reference. Each function counts distinct inputs. Local replay compares the exercise with a C99 integer reference on a separate finite sample. The two Lean 4.36.0 image records in receipts/originals.json refer to the archived sources before editorial changes. The proofs concern the Lean sources. Sample tests do not establish C99 equivalence for all inputs.

C59_wilsonAdvanceWord   ·   69648   ·   WilsonWords.wilsonAdvanceWord

C59_wilsonCursorWord   ·   4637   ·   WilsonWords.wilsonCursorWord

C60_rootSpanWord   ·   4637   ·   WilsonWords.rootSpanWord
