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

This independent worksheet compares C generated from an archived reference, the C99 exercise and Python integers on the inputs counted below. Rows are distinct within each function. Local replay compares the last two on a separate finite sample. The proof folder contains the original Lean sources. The file receipts/originals.json identifies both Lean 4.36 image checks. These proofs do not establish universal equivalence of the exercise code.

B52_key64   ·   69648   ·   Rotor.key64

B52_op64   ·   4637   ·   Rotor.op64

B52_pull64   ·   4637   ·   Rotor.pull64
