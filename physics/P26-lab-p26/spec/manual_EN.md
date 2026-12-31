# Virtual work in a clamped bar

Sum the work by element and find a displacement that attains the stiffness bound.

## Reproduce the update

Apply the adjugate to the load. Keep D=k(k+2c) as denominator. Equal displacements cancel the middle term.

With an ISO C99 compiler on a POSIX host (zero Python required), run ./verify.sh in the extracted folder. The replay checks saved cases and additional boundaries. This host experiment does not require Lean.

## A check by hand

With k=2 and c=3, a load of (5,0) gives displacement (25,15)/16.

## Assumptions

Three linear axial elements and two free nodes. Use equal outer stiffness k>0, central stiffness c≥0 and quasistatic loads.

## Limits

A zero determinant prevents unique recovery. Carry enough digits for the accumulated load.

## Functions and input order

Arguments and results are unsigned. The number gives the width in bits. Parentheses give argument order.

bondWord → copull_bar_bond(c u8, x u8) → u32

diagonalWord → copull_bar_diagonal(k u8, c u8, x u8) → u32

divisorWord → copull_bar_determinant(k u8, c u8) → u32

## What was checked

Find the Lean 4.36.0 source and the selected declarations under proof/. The theorems concern values under the stated assumptions. See receipts/ for the tested relation to the C99 code. Device numbers are column maxima from separately linked generated C entries. Hardware timing and convergence to a continuum are outside this result.

Lean 4.36.0  ·  Bar  ·  180 constants
