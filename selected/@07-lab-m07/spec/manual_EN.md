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

The counts below come from the archived comparison of generated C, the C99 exercise and an integer reference. Each function counts distinct inputs. Local replay compares the exercise with a C99 integer reference on a separate finite sample. The two Lean 4.36.0 image records in receipts/originals.json refer to the archived sources before editorial changes. The proofs concern the Lean sources. Sample tests do not establish C99 equivalence for all inputs.

B57_received64   ·   4637   ·   PrimeLedger.received64

B57_surpass64   ·   5733   ·   PrimeLedger.surpass64
