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

This independent worksheet compares C generated from an archived reference, the C99 exercise and Python integers on the inputs counted below. Rows are distinct within each function. Local replay compares the last two on a separate finite sample. The proof folder contains the original Lean sources. The file receipts/originals.json identifies both Lean 4.36 image checks. These proofs do not establish universal equivalence of the exercise code.

R70_changes   ·   4637   ·   Erdos231.Cube.changes

R70_gap   ·   4637   ·   Erdos231.Cube.gap

R70_ready   ·   69648   ·   Erdos231.Cube.ready

R70_spend   ·   4637   ·   Erdos231.Cube.spend
