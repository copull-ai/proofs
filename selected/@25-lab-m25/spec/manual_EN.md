# Remembering a threshold hit

Observe the remaining deficit and remember the first hit, including equality.

## Experiment

Feed a value equal to the threshold, then a smaller one.

Run ./verify.sh in the extracted directory on a POSIX host with an ISO C99 compiler (zero Python required). The number after u gives the unsigned bit width.

## By hand

Reading 7 against a threshold of 7 sets the bit. A subsequent 6 leaves it set.

## Conditions

Initialize memory to zero and supply a hit bit of 0 or 1.

## Limits

One bit cannot reconstruct the hit time or count.

## Order and width

C65_chainFreeWord → lesson_c65_chainFreeWord(threshold u64, score u64) → u64

C65_chainHitWord → lesson_c65_chainHitWord(threshold u64, score u64) → u64

C65_chainJoinWord → lesson_c65_chainJoinWord(seen u64, hit u64) → u64

## Scope of replay

The counts below come from the archived comparison of generated C, the C99 exercise and an integer reference. Each function counts distinct inputs. Local replay compares the exercise with a C99 integer reference on a separate finite sample. The two Lean 4.36.0 image records in receipts/originals.json refer to the archived sources before editorial changes. The proofs concern the Lean sources. Sample tests do not establish C99 equivalence for all inputs.

C65_chainFreeWord   ·   4637   ·   ChainTable.chainFreeWord

C65_chainHitWord   ·   4637   ·   ChainTable.chainHitWord

C65_chainJoinWord   ·   4637   ·   ChainTable.chainJoinWord
