# An open three-site Toda lattice

Exchange the order of two factors and track the characteristic polynomial through refactorization.

## Reproduce the update

For a forward step set A=x+u and C=xy+Av. Replace the five numerators over D by (A²C,C²,Axyz,Cyu,A²zv) and the denominator by ACD.

With an ISO C99 compiler on a POSIX host (zero Python required), run ./verify.sh in the extracted folder. The replay checks saved cases and additional boundaries. This host experiment does not require Lean.

## A check by hand

Starting with five ones, one forward step gives (12,9,2,3,4)/6.

## Assumptions

Use the open quotient-difference update with five positive initial values x,y,z,u,v. Choose the orientation at each step.

## Limits

The spectrum alone cannot distinguish orientations. Singular pivots and general continuous-time systems are excluded.

## Functions and input order

Arguments and results are unsigned. The number gives the width in bits. Parentheses give argument order.

bondWord → copull_toda_bond(x u8, y u8) → u32

edgeWord → copull_toda_edge(x u8, u u8, y u8) → u32

pivotWord → copull_toda_pivot(x u8, u u8, y u8, v u8) → u32

## What was checked

Find the Lean 4.36.0 source and the selected declarations under proof/. The theorems concern values under the stated assumptions. See receipts/ for the tested relation to the C99 code. Device numbers are column maxima from separately linked generated C entries. Hardware timing and convergence to a continuum are outside this result.

Lean 4.36.0  ·  Toda  ·  233 constants
