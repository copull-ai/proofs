# Detecting carry before addition

Compare remaining headroom with a second word before adding.

## Experiment

Fix one input at the largest word and change the other from 0 to 1.

Run ./verify.sh in the extracted directory on a POSIX host with an ISO C99 compiler (zero Python required). The number after u gives the unsigned bit width.

## By hand

Adding 0 to the largest word gives no carry. Adding 1 sets the carry.

## Conditions

Both inputs are unsigned 64-bit integers.

## Limits

Signed overflow and propagation through several words are excluded.

## Order and width

R72_addAlarm → lesson_r72_addAlarm(x u64, y u64) → u64

R72_nonzero → lesson_r72_nonzero(value u64) → u64

## Scope of replay

The counts below come from the archived comparison of generated C, the C99 exercise and an integer reference. Each function counts distinct inputs. Local replay compares the exercise with a C99 integer reference on a separate finite sample. The two Lean 4.36.0 image records in receipts/originals.json refer to the archived sources before editorial changes. The proofs concern the Lean sources. Sample tests do not establish C99 equivalence for all inputs.

R72_addAlarm   ·   4637   ·   Crystal.IntegerComplexity.Channels.addAlarm

R72_nonzero   ·   69648   ·   Crystal.IntegerComplexity.Channels.nonzero
