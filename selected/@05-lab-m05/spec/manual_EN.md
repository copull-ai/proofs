# Two rows of reversible keys

Give two rows of 31 items a single key. Recover the row and position.

## Experiment

Decode 31 and 32. Watch the index restart at the boundary.

Run ./verify.sh in the extracted directory on a POSIX host with an ISO C99 compiler (zero Python required). The number after u gives the unsigned bit width.

## By hand

The second row starts at 1 plus 31, or 32.

## Conditions

Indices run from 1 to 31 and the row bit is 0 or 1.

## Limits

Key 0 is invalid. The row bit alone does not establish validity.

## Order and width

C68_arcBaseWord → lesson_c68_arcBaseWord(k u64) → u64

C68_arcGoalWord → lesson_c68_arcGoalWord(k u64) → u64

C68_arcLeftWord → lesson_c68_arcLeftWord(k u64) → u64

C68_arcRightWord → lesson_c68_arcRightWord(k u64) → u64

C69_pairIndexWord → lesson_c69_pairIndexWord(code u64) → u64

C69_pairKeyWord → lesson_c69_pairKeyWord(index u64, side u64) → u64

C69_pairSwapWord → lesson_c69_pairSwapWord(code u64) → u64

## Scope of replay

The counts below come from the archived comparison of generated C, the C99 exercise and an integer reference. Each function counts distinct inputs. Local replay compares the exercise with a C99 integer reference on a separate finite sample. The two Lean 4.36.0 image records in receipts/originals.json refer to the archived sources before editorial changes. The proofs concern the Lean sources. Sample tests do not establish C99 equivalence for all inputs.

C68_arcBaseWord   ·   69648   ·   PowerArc.arcBaseWord

C68_arcGoalWord   ·   69648   ·   PowerArc.arcGoalWord

C68_arcLeftWord   ·   69648   ·   PowerArc.arcLeftWord

C68_arcRightWord   ·   69648   ·   PowerArc.arcRightWord

C69_pairIndexWord   ·   69648   ·   PowerClassification.pairIndexWord

C69_pairKeyWord   ·   4637   ·   PowerClassification.pairKeyWord

C69_pairSwapWord   ·   69648   ·   PowerClassification.pairSwapWord
