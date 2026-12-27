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

The counts below come from the archived comparison of generated C, the C99 exercise and an integer reference. Each function counts distinct inputs. Local replay compares the exercise with a C99 integer reference on a separate finite sample. The two Lean 4.36.0 image records in receipts/originals.json refer to the archived sources before editorial changes. The proofs concern the Lean sources. Sample tests do not establish C99 equivalence for all inputs.

S60_digit   ·   69648   ·   SignalMeter.digit

S60_disjoint   ·   69648   ·   SignalMeter.disjoint

S60_encode   ·   4637   ·   SignalMeter.encode
