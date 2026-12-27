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

The counts below come from the archived comparison of generated C, the C99 exercise and an integer reference. Each function counts distinct inputs. Local replay compares the exercise with a C99 integer reference on a separate finite sample. The two Lean 4.36.0 image records in receipts/originals.json refer to the archived sources before editorial changes. The proofs concern the Lean sources. Sample tests do not establish C99 equivalence for all inputs.

C63_echoReadWord   ·   4637   ·   OrderedMonitor.echoReadWord

C63_echoShareWord   ·   4637   ·   OrderedMonitor.echoShareWord
