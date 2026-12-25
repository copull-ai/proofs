# Appending a base-seven digit

Check a digit and a distance separately before appending the digit.

## Experiment

Multiply the current value by seven and add the validated digit.

Run ./verify.sh in the extracted directory on a POSIX host with an ISO C99 compiler (zero Python required). The number after u gives the unsigned bit width.

## By hand

Appending digit 6 to value 5 gives 41. Digit 7 is invalid.

## Conditions

Digits range from 0 to 6. Allowed distances run from 2 to 5.

## Limits

A wrapped result need not recover the original string uniquely.

## Order and width

S60_digit → lesson_s60_digit(x u64) → u64

S60_disjoint → lesson_s60_disjoint(distance u64) → u64

S60_encode → lesson_s60_encode(x u64, digit u64) → u64

## Scope of replay

This independent worksheet compares C generated from an archived reference, the C99 exercise and Python integers on the inputs counted below. Rows are distinct within each function. Local replay compares the last two on a separate finite sample. The proof folder contains the original Lean sources. The file receipts/originals.json identifies both Lean 4.36 image checks. These proofs do not establish universal equivalence of the exercise code.

S60_digit   ·   69648   ·   SignalMeter.digit

S60_disjoint   ·   69648   ·   SignalMeter.disjoint

S60_encode   ·   4637   ·   SignalMeter.encode
