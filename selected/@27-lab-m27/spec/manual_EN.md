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

The counts below come from the archived comparison of generated C, the C99 exercise and an integer reference. Each function counts distinct inputs. Local replay compares the exercise with a C99 integer reference on a separate finite sample. The two Lean 4.36.0 image records in receipts/originals.json refer to the archived sources before editorial changes. The proofs concern the Lean sources. Sample tests do not establish C99 equivalence for all inputs.

C58_pellScaleWord   ·   4637   ·   PellReserve.pellScaleWord

C58_pellStepWord   ·   5733   ·   PellReserve.pellStepWord
