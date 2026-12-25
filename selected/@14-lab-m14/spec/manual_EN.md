# Reversing the direction of transfer

Swap the two bins and compare the transferable amount and the order bit.

## Experiment

Reuse the functions of worksheet 4 and reverse both operands and direction.

Run ./verify.sh in the extracted directory on a POSIX host with an ISO C99 compiler (zero Python required). The number after u gives the unsigned bit width.

## By hand

The pairs 2, 8 with direction 0 and 8, 2 with direction 1 both give 6.

## Conditions

Direction zero uses the positive right-to-left difference. Other values select the reverse.

## Limits

A tie has zero gap in both directions. The order bit is not complemented there.

## Order and width

B51_aim64 → lesson_b51_aim64(a u64, b u64, direction u64) → u64

B51_bit64 → lesson_b51_bit64(a u64, b u64) → u64

B51_emit64 → lesson_b51_emit64(a u64, b u64, step u64) → u64

## Scope of replay

This independent worksheet compares C generated from an archived reference, the C99 exercise and Python integers on the inputs counted below. Rows are distinct within each function. Local replay compares the last two on a separate finite sample. The proof folder contains the original Lean sources. The file receipts/originals.json identifies both Lean 4.36 image checks. These proofs do not establish universal equivalence of the exercise code.

B51_aim64   ·   5733   ·   PulseWindow.aim64

B51_bit64   ·   4637   ·   PulseWindow.bit64

B51_emit64   ·   5733   ·   PulseWindow.emit64
