# Quaternion update for a symmetric top

A pair of integers defines both a midpoint step and a quaternion rotation. Track squared angular momentum and oriented volume.

## Reproduce the update

Check a²+b²=d² and compare the update with the action of quaternion (u,0,0,v).

With an ISO C99 compiler on a POSIX host (zero Python required), run ./verify.sh in the extracted folder. The replay checks saved cases and additional boundaries. This host experiment does not require Lean.

## A check by hand

With u=2 and v=1, (1,0,1) maps to (3,4,5)/5. Both squared lengths are 2.

## Assumptions

With d=u²+v², a=u²−v² and b=2uv, normalize (ax−by, ay+bx, dz) by d>0.

## Limits

The mechanical interpretation assumes zero torque, two equal principal moments, u>0 and v/u=hω/2. Volume comparisons use the same rotations on all vectors.

## Functions and input order

Arguments and results are unsigned. The number gives the width in bits. Parentheses give argument order.

axisWord → copull_top_axis(u u8, v u8, x u8) → u32

couplingWord → copull_top_coupling(u u8, v u8, x u8) → u32

diagonalWord → copull_top_diagonal(u u8, x u8) → u32

## What was checked

Find the Lean 4.36.0 source and the selected declarations under proof/. The theorems concern values under the stated assumptions. See receipts/ for the tested relation to the C99 code. Device numbers are column maxima from separately linked generated C entries. Hardware timing and convergence to a continuum are outside this result.

Lean 4.36.0  ·  Top  ·  197 constants
