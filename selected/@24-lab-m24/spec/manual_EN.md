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

The counts below come from the archived comparison of generated C, the C99 exercise and an integer reference. Each function counts distinct inputs. Local replay compares the exercise with a C99 integer reference on a separate finite sample. The two Lean 4.36.0 image records in receipts/originals.json refer to the archived sources before editorial changes. The proofs concern the Lean sources. Sample tests do not establish C99 equivalence for all inputs.

B49_order64   ·   5733   ·   Frobenius.Transfer.order64

B49_requested64   ·   5733   ·   Frobenius.Transfer.requested64

B50_count64   ·   4637   ·   Frobenius.Transfer.Gaps.count64

B50_mirror64   ·   4637   ·   Frobenius.Transfer.Gaps.mirror64
