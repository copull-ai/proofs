# Advection and its domain of dependence

Vary the upwind coefficient by one step and test when every admissible input stays in range.

## Reproduce the update

Set q to 4, move k from 3 to 5 and read the guard and central contribution.

With an ISO C99 compiler on a POSIX host (zero Python required), run ./verify.sh in the extracted folder. The replay checks saved cases and additional boundaries. This host experiment does not require Lean.

## A check by hand

Use q=4, k=5 and initial rows (1,0,1,…) and (0,1,0,…). After three steps the first row at index 0 has numerator (2k−q)³=216 and denominator q³=64.

## Assumptions

The one-dimensional direction is uniform at each step. Use a positive denominator q, a nonnegative numerator k and an initially valid flag.

## Limits

The test does not predict divergence of every individual input. Multistep denominators are mathematical integers.

## Functions and input order

Arguments and results are unsigned. The number gives the width in bits. Parentheses give argument order.

centerWord → copull_cfl_center(q u8, k u8, same u8, opposite u8) → u16

guardWord → copull_cfl_guard(active u8, q u8, k u8) → u8

sumWord → copull_cfl_sum(center u16, k u8, upstream u8) → u32

## What was checked

Find the Lean 4.36.0 source and the selected declarations under proof/. The theorems concern values under the stated assumptions. See receipts/ for the tested relation to the C99 code. Device numbers are column maxima from separately linked generated C entries. Hardware timing and convergence to a continuum are outside this result.

Lean 4.36.0  ·  Reach  ·  94 constants
