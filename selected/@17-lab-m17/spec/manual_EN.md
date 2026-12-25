# Testing the open half-period

Test a doubled step by subtraction and comparison without storing the doubled value.

## Experiment

Reuse worksheet 16 to find the last admitted step for even and odd periods.

Run ./verify.sh in the extracted directory on a POSIX host with an ISO C99 compiler (zero Python required). The number after u gives the unsigned bit width.

## By hand

Step 4 fails for period 8 and passes for period 9.

## Conditions

Speed and step are nonnegative. The midpoint itself is excluded.

## Limits

This discrete comparison gives no continuous turnaround time.

## Order and width

S58_count → lesson_s58_count(length u64, position u64) → u64

S58_middle → lesson_s58_middle(speed u64, step u64) → u64

S58_tick → lesson_s58_tick(j u64) → u64

S58_top → lesson_s58_top(x u64) → u64

S58_turn → lesson_s58_turn(x u64) → u64

S58_undo → lesson_s58_undo(newpos u64, speed u64) → u64

## Scope of replay

This independent worksheet compares C generated from an archived reference, the C99 exercise and Python integers on the inputs counted below. Rows are distinct within each function. Local replay compares the last two on a separate finite sample. The proof folder contains the original Lean sources. The file receipts/originals.json identifies both Lean 4.36 image checks. These proofs do not establish universal equivalence of the exercise code.

S58_count   ·   4637   ·   RaceClock.count

S58_middle   ·   4637   ·   RaceClock.middle

S58_tick   ·   69648   ·   RaceClock.tick

S58_top   ·   69648   ·   RaceClock.top

S58_turn   ·   69648   ·   RaceClock.turn

S58_undo   ·   4637   ·   RaceClock.undo
