# Binary complement and ternary inverse

Compare binary complement with additive inversion on three symbols.

## Experiment

Check the ternary alphabet first and apply inversion twice.

Run ./verify.sh in the extracted directory on a POSIX host with an ISO C99 compiler (zero Python required). The number after u gives the unsigned bit width.

## By hand

Inversion exchanges 1 and 2 and fixes 0. A binary complement maps 0 to 1.

## Conditions

Complements use 0 and 1. Inversion uses the three residues 0 through 2.

## Limits

No involution is claimed for arbitrary words outside the declared alphabet.

## Order and width

S61_flip → lesson_s61_flip(bit u64) → u64

S61_same → lesson_s61_same(left u64, right u64) → u64

S61_sum → lesson_s61_sum(left u64, right u64) → u64

S62_equal → lesson_s62_equal(a u64, b u64) → u64

S62_opp → lesson_s62_opp(x u64) → u64

S62_trit → lesson_s62_trit(x u64) → u64

## Scope of replay

The counts below come from the archived comparison of generated C, the C99 exercise and an integer reference. Each function counts distinct inputs. Local replay compares the exercise with a C99 integer reference on a separate finite sample. The two Lean 4.36.0 image records in receipts/originals.json refer to the archived sources before editorial changes. The proofs concern the Lean sources. Sample tests do not establish C99 equivalence for all inputs.

S61_flip   ·   69648   ·   CircuitMeter.flip

S61_same   ·   4637   ·   CircuitMeter.same

S61_sum   ·   4637   ·   CircuitMeter.sum

S62_equal   ·   4637   ·   CubeMeter.equal

S62_opp   ·   69648   ·   CubeMeter.opp

S62_trit   ·   69648   ·   CubeMeter.trit
