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

The counts below come from the archived comparison of generated C, the C99 exercise and an integer reference. Each function counts distinct inputs. Local replay compares the exercise with a C99 integer reference on a separate finite sample. The two Lean 4.36.0 image records in receipts/originals.json refer to the archived sources before editorial changes. The proofs concern the Lean sources. Sample tests do not establish C99 equivalence for all inputs.

C62_areaRowWord   ·   4637   ·   TwoSquareEngine.areaRowWord

C62_areaTipWord   ·   69648   ·   TwoSquareEngine.areaTipWord
