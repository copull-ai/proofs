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

The counts below come from the archived comparison of generated C, the C99 exercise and an integer reference. Each function counts distinct inputs. Local replay compares the exercise with a C99 integer reference on a separate finite sample. The two Lean 4.36.0 image records in receipts/originals.json refer to the archived sources before editorial changes. The proofs concern the Lean sources. Sample tests do not establish C99 equivalence for all inputs.

B51_aim64   ·   5733   ·   PulseWindow.aim64

B51_bit64   ·   4637   ·   PulseWindow.bit64

B51_emit64   ·   5733   ·   PulseWindow.emit64
