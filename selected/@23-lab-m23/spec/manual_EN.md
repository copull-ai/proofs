# Counting square shells

Count the sites added by growing a square and locate a row within the count.

## Experiment

Subtract two successive squares and compare with the shell count.

Run ./verify.sh in the extracted directory on a POSIX host with an ISO C99 compiler (zero Python required). The number after u gives the unsigned bit width.

## By hand

Growing a square from side 3 to 4 adds 16 minus 9, or 7 sites.

## Conditions

The radius is nonnegative. Row positions start at 1.

## Limits

Counts above 64 bits give only the low word.

## Order and width

C62_areaRowWord → lesson_c62_areaRowWord(r u64, m u64) → u64

C62_areaTipWord → lesson_c62_areaTipWord(radius u64) → u64

## Scope of replay

This independent worksheet compares C generated from an archived reference, the C99 exercise and Python integers on the inputs counted below. Rows are distinct within each function. Local replay compares the last two on a separate finite sample. The proof folder contains the original Lean sources. The file receipts/originals.json identifies both Lean 4.36 image checks. These proofs do not establish universal equivalence of the exercise code.

C62_areaRowWord   ·   4637   ·   TwoSquareEngine.areaRowWord

C62_areaTipWord   ·   69648   ·   TwoSquareEngine.areaTipWord
