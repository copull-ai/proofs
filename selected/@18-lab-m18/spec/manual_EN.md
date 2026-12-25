# Positive radius and contact codes

Check a positive equality and separate the zero-radius case.

## Experiment

Compare the equality test on two zero radii and two unit radii.

Run ./verify.sh in the extracted directory on a POSIX host with an ISO C99 compiler (zero Python required). The number after u gives the unsigned bit width.

## By hand

The pair 0, 0 fails. The pair 1, 1 passes. Code 2 is not contact.

## Conditions

Equal radii must be positive. Only code 1 denotes contact.

## Limits

A geometric derivation of the contact code is outside the exercise.

## Order and width

S59_area → lesson_s59_area(a u64, b u64) → u64

S59_contact → lesson_s59_contact(code u64) → u64

S59_radius → lesson_s59_radius(s u64, z u64) → u64

## Scope of replay

This independent worksheet compares C generated from an archived reference, the C99 exercise and Python integers on the inputs counted below. Rows are distinct within each function. Local replay compares the last two on a separate finite sample. The proof folder contains the original Lean sources. The file receipts/originals.json identifies both Lean 4.36 image checks. These proofs do not establish universal equivalence of the exercise code.

S59_area   ·   4637   ·   ShellMeter.area

S59_contact   ·   69648   ·   ShellMeter.contact

S59_radius   ·   4637   ·   ShellMeter.radius
