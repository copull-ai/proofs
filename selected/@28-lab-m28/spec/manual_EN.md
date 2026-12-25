# Reversing a two-term recurrence

Advance a pair with a product and a difference. Keeping one component makes reversal possible.

## Experiment

Use the same factor in the forward and reverse steps.

Run ./verify.sh in the extracted directory on a POSIX host with an ISO C99 compiler (zero Python required). The number after u gives the unsigned bit width.

## By hand

Factor 3 sends 4,5 to 7,4. Subtracting 7 from three times 4 recovers 5.

## Conditions

Phase 2 advances the pair. Products and differences are taken modulo 2 to the power 64.

## Limits

Positivity and monotone growth over the integers are not assumed.

## Order and width

C61_vietaFirstWord → lesson_c61_vietaFirstWord(phase u64, scale u64, a u64, b u64) → u64

C61_vietaReverseWord → lesson_c61_vietaReverseWord(scale u64, a u64, b u64) → u64

C61_vietaSecondWord → lesson_c61_vietaSecondWord(phase u64, a u64, b u64) → u64

## Scope of replay

This independent worksheet compares C generated from an archived reference, the C99 exercise and Python integers on the inputs counted below. Rows are distinct within each function. Local replay compares the last two on a separate finite sample. The proof folder contains the original Lean sources. The file receipts/originals.json identifies both Lean 4.36 image checks. These proofs do not establish universal equivalence of the exercise code.

C61_vietaFirstWord   ·   14929   ·   VietaEngine.vietaFirstWord

C61_vietaReverseWord   ·   5733   ·   VietaEngine.vietaReverseWord

C61_vietaSecondWord   ·   5733   ·   VietaEngine.vietaSecondWord
