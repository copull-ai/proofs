# A 16-bit quotient bound

Compare against a product to test quotient width without forming the quotient.

## Experiment

Test the boundary at 65536 times the divisor and its neighbors.

Run ./verify.sh in the extracted directory on a POSIX host with an ISO C99 compiler (zero Python required). The number after u gives the unsigned bit width.

## By hand

A divisor of 3 admits 196607 and rejects 196608.

## Conditions

The divisor ranges from 1 through 2 to the power 32. The total is nonnegative.

## Limits

Zero and oversized divisors are rejected. The separate product returns only the low word.

## Order and width

S56_fitProduct → lesson_s56_fitProduct(factor u64, digit u64) → u64

S56_validQuot → lesson_s56_validQuot(total u64, divisor u64) → u64

## Scope of replay

The counts below come from the archived comparison of generated C, the C99 exercise and an integer reference. Each function counts distinct inputs. Local replay compares the exercise with a C99 integer reference on a separate finite sample. The two Lean 4.36.0 image records in receipts/originals.json refer to the archived sources before editorial changes. The proofs concern the Lean sources. Sample tests do not establish C99 equivalence for all inputs.

S56_fitProduct   ·   4637   ·   PrimeReadout.fitProduct

S56_validQuot   ·   4637   ·   PrimeReadout.validQuot
