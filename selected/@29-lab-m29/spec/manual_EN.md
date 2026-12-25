# Three outcomes from two observations

Ignore the second observation when the first is zero. Otherwise distinguish zero from nonzero.

## Experiment

Enumerate the four zero and nonzero pairs.

Run ./verify.sh in the extracted directory on a POSIX host with an ISO C99 compiler (zero Python required). The number after u gives the unsigned bit width.

## By hand

The pairs 0,0 and 0,1 both give 0. Pairs 1,0 and 1,1 give 1 and 2.

## Conditions

Fix observation order and use output symbols 0, 1 and 2.

## Limits

Actual magnitudes and history cannot be recovered.

## Order and width

C63_echoReadWord → lesson_c63_echoReadWord(hi u64, lo u64) → u64

C63_echoShareWord → lesson_c63_echoShareWord(left u64, right u64) → u64

## Scope of replay

This independent worksheet compares C generated from an archived reference, the C99 exercise and Python integers on the inputs counted below. Rows are distinct within each function. Local replay compares the last two on a separate finite sample. The proof folder contains the original Lean sources. The file receipts/originals.json identifies both Lean 4.36 image checks. These proofs do not establish universal equivalence of the exercise code.

C63_echoReadWord   ·   4637   ·   OrderedMonitor.echoReadWord

C63_echoShareWord   ·   4637   ·   OrderedMonitor.echoShareWord
