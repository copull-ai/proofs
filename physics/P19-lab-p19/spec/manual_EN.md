# Straight-line constraint and work

Project the trial point onto a line. Account separately for the work of the applied impulse and the removed normal component.

## Reproduce the update

Form dx−(n·x−c)n, normalize by d and compare squared distances with alternative admissible points.

With an ISO C99 compiler on a POSIX host (zero Python required), run ./verify.sh in the extracted folder. The replay checks saved cases and additional boundaries. This host experiment does not require Lean.

## A check by hand

With n=(1,1), c=2 the nearest point to (3,1) is (2,0). Squared distance is 2, compared with 4 for (1,1).

## Assumptions

Take unit mass and step, fixed normal n and line n·p=c with d=n·n>0. Project position using c and velocity using zero.

## Limits

Express velocity increments with the current denominator. Multiply that denominator and the numerator of the line constant by d each step. The constraint holds after step one, even from an infeasible start. Curved or moving constraints and general collisions are excluded.

## Functions and input order

Arguments and results are unsigned. The number gives the width in bits. Parentheses give argument order.

blendWord → copull_guide_blend(a u8, b u8, x u8, c u8) → u32

mixedWord → copull_guide_mixed(a u8, b u8, y u8) → u32

weightWord → copull_guide_weight(a u8, b u8, c u8) → u32

## What was checked

Find the Lean 4.36.0 source and the selected declarations under proof/. The theorems concern values under the stated assumptions. See receipts/ for the tested relation to the C99 code. Device numbers are column maxima from separately linked generated C entries. Hardware timing and convergence to a continuum are outside this result.

Lean 4.36.0  ·  Guide  ·  192 constants
