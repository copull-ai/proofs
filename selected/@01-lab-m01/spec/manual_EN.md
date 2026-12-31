# Switches and remaining distance

Detect a change of position and spend exactly the distance to the target.

## Experiment

Swap the endpoints. Compare the gap and the final position.

Run ./verify.sh in the extracted directory on a POSIX host with an ISO C99 compiler (zero Python required). The number after u gives the unsigned bit width.

## By hand

From 9 to 4, the gap is 5. Subtracting 5 from 9 reaches 4.

## Conditions

Positions are unsigned 64-bit words. A separate bit tests whether doubling fits.

## Limits

No duration or speed is inferred.

## Order and width

R70_changes → lesson_r70_changes(before u64, after u64) → u64

R70_gap → lesson_r70_gap(x u64, y u64) → u64

R70_ready → lesson_r70_ready(position u64) → u64

R70_spend → lesson_r70_spend(x u64, y u64) → u64

## Scope of replay

The counts below come from the archived comparison of generated C, the C99 exercise and an integer reference. Each function counts distinct inputs. Local replay compares the exercise with a C99 integer reference on a separate finite sample. The two Lean 4.36.0 image records in receipts/originals.json refer to the archived sources before editorial changes. The proofs concern the Lean sources. Sample tests do not establish C99 equivalence for all inputs.

R70_changes   ·   4637   ·   Erdos_231.Cube.changes

R70_gap   ·   4637   ·   Erdos_231.Cube.gap

R70_ready   ·   69648   ·   Erdos_231.Cube.ready

R70_spend   ·   4637   ·   Erdos_231.Cube.spend
