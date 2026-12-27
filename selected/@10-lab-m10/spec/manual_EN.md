# Rising edges with two inhibits

Detect a change from zero to nonzero and admit it when both inhibits are clear.

## Experiment

Activate each inhibit separately. Compare detection with permission.

Run ./verify.sh in the extracted directory on a POSIX host with an ISO C99 compiler (zero Python required). The number after u gives the unsigned bit width.

## By hand

The transition from 0 to 7 is a rise. Either inhibit clears permission.

## Conditions

Pass two consecutive samples in time order.

## Limits

Short pulses between samples and asynchronous signals are excluded.

## Order and width

B55_critical64 → lesson_b55_critical64(before u64, after u64) → u64

B55_permit64 → lesson_b55_permit64(edge u64, shut_a u64, shut_b u64) → u64

## Scope of replay

The counts below come from the archived comparison of generated C, the C99 exercise and an integer reference. Each function counts distinct inputs. Local replay compares the exercise with a C99 integer reference on a separate finite sample. The two Lean 4.36.0 image records in receipts/originals.json refer to the archived sources before editorial changes. The proofs concern the Lean sources. Sample tests do not establish C99 equivalence for all inputs.

B55_critical64   ·   4637   ·   ResilientCuts.critical64

B55_permit64   ·   5733   ·   ResilientCuts.permit64
