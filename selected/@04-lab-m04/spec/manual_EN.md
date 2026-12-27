# Transfer and pair order

Check the order of two bins after a transfer from the larger bin.

## Experiment

Raise the request one unit at a time and watch where equality occurs.

Run ./verify.sh in the extracted directory on a POSIX host with an ISO C99 compiler (zero Python required). The number after u gives the unsigned bit width.

## By hand

Moving 3 between 2 and 8 gives 5 and 5, so the strict comparison clears.

## Conditions

Move the whole requested amount only if it fits within the gap.

## Limits

A request above the gap leaves both bins unchanged.

## Order and width

B51_aim64 → lesson_b51_aim64(a u64, b u64, direction u64) → u64

B51_bit64 → lesson_b51_bit64(a u64, b u64) → u64

B51_emit64 → lesson_b51_emit64(a u64, b u64, step u64) → u64

## Scope of replay

The counts below come from the archived comparison of generated C, the C99 exercise and an integer reference. Each function counts distinct inputs. Local replay compares the exercise with a C99 integer reference on a separate finite sample. The two Lean 4.36.0 image records in receipts/originals.json refer to the archived sources before editorial changes. The proofs concern the Lean sources. Sample tests do not establish C99 equivalence for all inputs.

B51_aim64   ·   5733   ·   PulseWindow.aim64

B51_bit64   ·   4637   ·   PulseWindow.bit64

B51_emit64   ·   5733   ·   PulseWindow.emit64
