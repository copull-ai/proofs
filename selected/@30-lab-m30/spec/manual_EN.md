# Neighboring moduli

Read a difference with two moduli and distinguish the zero represented by the largest word.

## Experiment

Set the subtrahend to zero and the other input to the largest word. Compare both moduli.

Run ./verify.sh in the extracted directory on a POSIX host with an ISO C99 compiler (zero Python required). The number after u gives the unsigned bit width.

## By hand

The largest word minus zero stays unchanged under word subtraction. The smaller modulus gives zero.

## Conditions

The moduli are 2 to the power 64 and one less than that.

## Limits

Only a residue of a difference is observed. The pair of inputs is not identifiable.

## Order and width

C64_duoMinusWord → lesson_c64_duoMinusWord(y u64, value u64) → u64

C64_duoPlusWord → lesson_c64_duoPlusWord(y u64, value u64) → u64

C64_duoUpperWord → lesson_c64_duoUpperWord(low u64, second u64) → u64

## Scope of replay

The counts below come from the archived comparison of generated C, the C99 exercise and an integer reference. Each function counts distinct inputs. Local replay compares the exercise with a C99 integer reference on a separate finite sample. The two Lean 4.36.0 image records in receipts/originals.json refer to the archived sources before editorial changes. The proofs concern the Lean sources. Sample tests do not establish C99 equivalence for all inputs.

C64_duoMinusWord   ·   4637   ·   CoupledFactor.duoMinusWord

C64_duoPlusWord   ·   4637   ·   CoupledFactor.duoPlusWord

C64_duoUpperWord   ·   4637   ·   CoupledFactor.duoUpperWord
