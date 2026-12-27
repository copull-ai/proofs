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

The counts below come from the archived comparison of generated C, the C99 exercise and an integer reference. Each function counts distinct inputs. Local replay compares the exercise with a C99 integer reference on a separate finite sample. The two Lean 4.36.0 image records in receipts/originals.json refer to the archived sources before editorial changes. The proofs concern the Lean sources. Sample tests do not establish C99 equivalence for all inputs.

S58_count   ·   4637   ·   RaceClock.count

S58_middle   ·   4637   ·   RaceClock.middle

S58_tick   ·   69648   ·   RaceClock.tick

S58_top   ·   69648   ·   RaceClock.top

S58_turn   ·   69648   ·   RaceClock.turn

S58_undo   ·   4637   ·   RaceClock.undo
