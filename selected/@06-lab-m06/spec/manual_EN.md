# Positive increments with three observations

Clip decreases to zero and detect three simultaneous positive observations.

## Experiment

Form three successive rises and set the middle one to zero.

Run ./verify.sh in the extracted directory on a POSIX host with an ISO C99 compiler (zero Python required). The number after u gives the unsigned bit width.

## By hand

Samples 3, 6, 6, 8 give rises 3, 0, 2. The joint test fails.

## Conditions

Compare before subtracting. Observations must be nonnegative.

## Limits

The aggregate does not recover the series or the loss.

## Order and width

B56_rise64 → lesson_b56_rise64(before u64, after u64) → u64

B56_triple64 → lesson_b56_triple64(a u64, b u64, c u64) → u64

## Scope of replay

The counts below come from the archived comparison of generated C, the C99 exercise and an integer reference. Each function counts distinct inputs. Local replay compares the exercise with a C99 integer reference on a separate finite sample. The two Lean 4.36.0 image records in receipts/originals.json refer to the archived sources before editorial changes. The proofs concern the Lean sources. Sample tests do not establish C99 equivalence for all inputs.

B56_rise64   ·   4637   ·   PulseTriples.rise64

B56_triple64   ·   5733   ·   PulseTriples.triple64
