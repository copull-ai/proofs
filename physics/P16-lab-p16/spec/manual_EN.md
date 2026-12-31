# Area and the Verlet invariant

Step an oscillator in either direction and find a time step where area is preserved but the position can grow without bound.

## Reproduce the update

With d=2s² take a half kick w=v−tq. Form Q=dq+tw and V=dw−tQ. Both new numerators share denominator d.

With an ISO C99 compiler on a POSIX host (zero Python required), run ./verify.sh in the extracted folder. The replay checks saved cases and additional boundaries. This host experiment does not require Lean.

## A check by hand

For s=t=1, (2,0) becomes (1,−3). Both give 12. At t=2s the position term vanishes.

## Assumptions

Unit mass and natural frequency. Use s>0, v=2sp and a fixed step magnitude t/s. The invariant form (4s²−t²)q²+v² is positive definite for t<2s.

## Limits

The physical energy has time-independent bounds in the positive definite range. It may oscillate within them.

## Functions and input order

Arguments and results are unsigned. The number gives the width in bits. Parentheses give argument order.

kickWord → copull_verlet_kick(t u8, x u8) → u16

scaleWord → copull_verlet_scale(s u8, x u8) → u32

stableWord → copull_verlet_stable(s u8, t u8) → u8

## What was checked

Find the Lean 4.36.0 source and the selected declarations under proof/. The theorems concern values under the stated assumptions. See receipts/ for the tested relation to the C99 code. Device numbers are column maxima from separately linked generated C entries. Hardware timing and convergence to a continuum are outside this result.

Lean 4.36.0  ·  Verlet  ·  180 constants
