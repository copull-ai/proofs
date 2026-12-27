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

The counts below come from the archived comparison of generated C, the C99 exercise and an integer reference. Each function counts distinct inputs. Local replay compares the exercise with a C99 integer reference on a separate finite sample. The two Lean 4.36.0 image records in receipts/originals.json refer to the archived sources before editorial changes. The proofs concern the Lean sources. Sample tests do not establish C99 equivalence for all inputs.

R71_clamp   ·   4637   ·   Erdos493.Layout.clamp

R71_direct   ·   4637   ·   Erdos493.Layout.direct
