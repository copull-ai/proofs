# A divergence-free projection on a triangle

Project three edge values using a common numerator. Check the pressure gradient and orthogonality using integers.

## Reproduce the update

Form pressure numerators A=2z+y, B=2x+z, C=2y+x. Check 3x+A=S+B and its two cyclic counterparts.

With an ISO C99 compiler on a POSIX host (zero Python required), run ./verify.sh in the extracted folder. The replay checks saved cases and additional boundaries. This host experiment does not require Lean.

## A check by hand

Edges 8,2,1 give S=11 and pressure numerators 4,17,12. The scaled residuals 13,−5,−8 sum to zero.

## Assumptions

On a directed three-cycle with unit weights, the projection is S/3 on each edge for S=x+y+z. The residual is orthogonal to every divergence-free test flow.

## Limits

Entries return numerators. Pressure is free up to an additive constant. Other domains and boundary conditions are outside the construction.

## Functions and input order

Arguments and results are unsigned. The number gives the width in bits. Parentheses give argument order.

pickWord → copull_hodge_pick(control u8, at_zero u8, otherwise u8) → u8

pressureWord → copull_hodge_pressure(repeated u8, other u8) → u32

projectWord → copull_hodge_project(x u8, y u8, z u8) → u32

## What was checked

Find the Lean 4.36.0 source and the selected declarations under proof/. The theorems concern values under the stated assumptions. See receipts/ for the tested relation to the C99 code. Device numbers are column maxima from separately linked generated C entries. Hardware timing and convergence to a continuum are outside this result.

Lean 4.36.0  ·  CycleHodge  ·  83 constants
