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

This independent worksheet compares C generated from an archived reference, the C99 exercise and Python integers on the inputs counted below. Rows are distinct within each function. Local replay compares the last two on a separate finite sample. The proof folder contains the original Lean sources. The file receipts/originals.json identifies both Lean 4.36 image checks. These proofs do not establish universal equivalence of the exercise code.

C65_chainFreeWord   ·   4637   ·   ChainTable.chainFreeWord

C65_chainHitWord   ·   4637   ·   ChainTable.chainHitWord

C65_chainJoinWord   ·   4637   ·   ChainTable.chainJoinWord
