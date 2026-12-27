# Composition in seven classes

Reduce two words to seven classes and trace a weighted sum with coefficient four.

## Experiment

Pick one input at most 2⁶⁴−8. Increase only that input by 7 and check that all three outputs remain unchanged.

Run ./verify.sh in the extracted directory on a POSIX host with an ISO C99 compiler (zero Python required). The number after u gives the unsigned bit width.

## By hand

Inputs 2 and 1 give the weighted sum 9 and representative 2.

## Conditions

Representatives run from 0 to 6. Inputs are unsigned 64-bit words.

## Limits

Wrapping an intermediate to one word first can change the result.

## Order and width

B52_key64 → lesson_b52_key64(x u64) → u64

B52_op64 → lesson_b52_op64(y u64, x u64) → u64

B52_pull64 → lesson_b52_pull64(y u64, x u64) → u64

## Scope of replay

The counts below come from the archived comparison of generated C, the C99 exercise and an integer reference. Each function counts distinct inputs. Local replay compares the exercise with a C99 integer reference on a separate finite sample. The two Lean 4.36.0 image records in receipts/originals.json refer to the archived sources before editorial changes. The proofs concern the Lean sources. Sample tests do not establish C99 equivalence for all inputs.

B52_key64   ·   69648   ·   Rotor.key64

B52_op64   ·   4637   ·   Rotor.op64

B52_pull64   ·   4637   ·   Rotor.pull64
