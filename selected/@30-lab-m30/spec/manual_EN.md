# Neighboring moduli

Read a difference with two moduli and distinguish the zero represented by the largest word.

## Experiment

Set the subtrahend to zero and the other input to the largest word. Compare both moduli.

Run ./verify.sh in the extracted directory on a POSIX host with an ISO C99 compiler (zero Python required). The number after u gives the unsigned bit width.

## By hand

The largest word minus zero stays unchanged under word subtraction. The smaller modulus gives zero.

## Conditions

The moduli are 2 to the power 64 and one less than that.

## Limits

Only a residue of a difference is observed. The pair of inputs is not identifiable.

## Order and width

C64_duoMinusWord → lesson_c64_duoMinusWord(y u64, value u64) → u64

C64_duoPlusWord → lesson_c64_duoPlusWord(y u64, value u64) → u64

C64_duoUpperWord → lesson_c64_duoUpperWord(low u64, second u64) → u64

## Scope of replay

This independent worksheet compares C generated from an archived reference, the C99 exercise and Python integers on the inputs counted below. Rows are distinct within each function. Local replay compares the last two on a separate finite sample. The proof folder contains the original Lean sources. The file receipts/originals.json identifies both Lean 4.36 image checks. These proofs do not establish universal equivalence of the exercise code.

C64_duoMinusWord   ·   4637   ·   CoupledFactor.duoMinusWord

C64_duoPlusWord   ·   4637   ·   CoupledFactor.duoPlusWord

C64_duoUpperWord   ·   4637   ·   CoupledFactor.duoUpperWord
