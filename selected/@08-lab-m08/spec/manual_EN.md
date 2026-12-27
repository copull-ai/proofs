# Reversing a word sum

Observe a carry separately and recover one summand from the result and two known inputs.

## Experiment

Add 1 to the largest word and recover the second term.

Run ./verify.sh in the extracted directory on a POSIX host with an ISO C99 compiler (zero Python required). The number after u gives the unsigned bit width.

## By hand

The largest word plus 1 gives 0 with carry 1.

## Conditions

Addition and reversal are modulo 2 to the power 64.

## Limits

The carry indicator covers only the first two addends.

## Order and width

B58_payload64 → lesson_b58_payload64(x u64, y u64, carry u64) → u64

B58_spill64 → lesson_b58_spill64(x u64, y u64) → u64

B59_payload64 → lesson_b59_payload64(x u64, y u64, carry u64) → u64

B59_reverse64 → lesson_b59_reverse64(value u64, x u64, carry u64) → u64

## Scope of replay

The counts below come from the archived comparison of generated C, the C99 exercise and an integer reference. Each function counts distinct inputs. Local replay compares the exercise with a C99 integer reference on a separate finite sample. The two Lean 4.36.0 image records in receipts/originals.json refer to the archived sources before editorial changes. The proofs concern the Lean sources. Sample tests do not establish C99 equivalence for all inputs.

B58_payload64   ·   5733   ·   PowerRegisters.payload64

B58_spill64   ·   4637   ·   PowerRegisters.spill64

B59_payload64   ·   5733   ·   PowerRegisters.payload64

B59_reverse64   ·   5733   ·   PowerRegisters.reverse64
