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

The counts below come from the archived comparison of generated C, the C99 exercise and an integer reference. Each function counts distinct inputs. Local replay compares the exercise with a C99 integer reference on a separate finite sample. The two Lean 4.36.0 image records in receipts/originals.json refer to the archived sources before editorial changes. The proofs concern the Lean sources. Sample tests do not establish C99 equivalence for all inputs.

S59_area   ·   4637   ·   ShellMeter.area

S59_contact   ·   69648   ·   ShellMeter.contact

S59_radius   ·   4637   ·   ShellMeter.radius
