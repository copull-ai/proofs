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

The counts below come from the archived comparison of generated C, the C99 exercise and an integer reference. Each function counts distinct inputs. Local replay compares the exercise with a C99 integer reference on a separate finite sample. The two Lean 4.36.0 image records in receipts/originals.json refer to the archived sources before editorial changes. The proofs concern the Lean sources. Sample tests do not establish C99 equivalence for all inputs.

C66_lcmBothWord   ·   4637   ·   LcmMonitor.lcmBothWord

C66_lcmEvenWord   ·   69648   ·   LcmMonitor.lcmEvenWord

C66_lcmUpperWord   ·   4637   ·   LcmMonitor.lcmUpperWord
