# Central forces and swept area

Read areal velocity from consecutive positions. Which impulses preserve it?

## Reproduce the update

Set c=d(2b−a)−kb+f. The new numerator pair (db,c) has denominator dD. Check (db)×c=d²(a×b)+d(b×f).

With an ISO C99 compiler on a POSIX host (zero Python required), run ./verify.sh in the extracted folder. The replay checks saved cases and additional boundaries. This host experiment does not require Lean.

## A check by hand

From (1,0) and (0,1) with d=1, k=2, f=0, the pair returns after four steps.

## Assumptions

Use positive denominators D and d and constant step h>0. The areal velocity for position numerators a,b is (a×b)/(2hD²).

## Limits

The inverse-square case requires r²=b·b, r>0 and kr³=dμh²D³. Area conservation alone does not determine the orbit.

## Functions and input order

Arguments and results are unsigned. The number gives the width in bits. Parentheses give argument order.

carryWord → copull_kepler_carry(d u8, x u8) → u16

forceWord → copull_kepler_force(d u8, k u8, a u8, b u8) → u32

radialWord → copull_kepler_radial(k u8, radius u8) → u32

## What was checked

Find the Lean 4.36.0 source and the selected declarations under proof/. The theorems concern values under the stated assumptions. See receipts/ for the tested relation to the C99 code. Device numbers are column maxima from separately linked generated C entries. Hardware timing and convergence to a continuum are outside this result.

Lean 4.36.0  ·  Kepler  ·  196 constants
