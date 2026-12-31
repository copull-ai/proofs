# Impulse at a fluid–structure interface

Split a fluid impulse between two nodes. Check momentum cancellation and energy loss at contact separately.

## Reproduce the update

For trial velocities (F,S,T)/D set j=dF−aS−bT and I=d²+a²+b². After matching, the numerators are I(F,S,T)+(−dj,aj,bj) and the denominator is ID.

With an ISO C99 compiler on a POSIX host (zero Python required), run ./verify.sh in the extracted folder. The replay checks saved cases and additional boundaries. This host experiment does not require Lean.

## A check by hand

At a=2, b=3 and j=−27 the correction (135,−54,−81) sums to zero.

## Assumptions

Model a fluid plug and two nodes of unit mass with a unit spring. Use the normal direction and nonnegative weights a,b with d=a+b>0.

## Limits

Virtual work after matching can vanish despite energy lost during matching. Tangential motion and moving geometry are excluded.

## Functions and input order

Arguments and results are unsigned. The number gives the width in bits. Parentheses give argument order.

inertiaWord → copull_fsi_inertia(a u8, b u8, x u8) → u32

loadWord → copull_fsi_load(a u8, x u8) → u32

resultantWord → copull_fsi_resultant(a u8, b u8, x u8) → u32

springWord → copull_fsi_spring(x u8, y u8) → u32

## What was checked

Find the Lean 4.36.0 source and the selected declarations under proof/. The theorems concern values under the stated assumptions. See receipts/ for the tested relation to the C99 code. Device numbers are column maxima from separately linked generated C entries. Hardware timing and convergence to a continuum are outside this result.

Lean 4.36.0  ·  Coupling  ·  256 constants
