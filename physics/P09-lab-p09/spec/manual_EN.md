# A lake at rest over a step

Reconstruct the depth at a bed step and restore the missing pressure on each side.

## Reproduce the update

Hold the free surface fixed. Compare the force before and after the bed correction on the lower side.

With an ISO C99 compiler on a POSIX host (zero Python required), run ./verify.sh in the extracted folder. The replay checks saved cases and additional boundaries. This host experiment does not require Lean.

## A check by hand

Level 5 over beds 1 and 3 gives reconstructed depth 2 on both sides. The lower-side numerator changes from 8 to 32.

## Assumptions

Use a fixed bed, nonnegative depths from a common water level and initial rest. At each step take q>0 and impose the balances at rest. Inflow and outflow use the same coefficient on each face. Both sides use the same gravity factor.

## Limits

A dry peak can isolate two pools. Balanced faces alone do not imply one common water level.

## Functions and input order

Arguments and results are unsigned. The number gives the width in bits. Parentheses give argument order.

crestWord → copull_lake_crest(b u8, c u8) → u8

depthWord → copull_lake_depth(h u8, b u8, c u8) → u8

fluxWord → copull_lake_flux(speed u8, depth u8) → u16

forceWord → copull_lake_force(h u8, d u8, e u8) → u32

levelWord → copull_lake_level(bottom u8, depth u8) → u16

sourceWord → copull_lake_source(h u8, d u8) → u16

## What was checked

Find the Lean 4.36.0 source and the selected declarations under proof/. The theorems concern values under the stated assumptions. See receipts/ for the tested relation to the C99 code. Device numbers are column maxima from separately linked generated C entries. Hardware timing and convergence to a continuum are outside this result.

Lean 4.36.0  ·  Lake  ·  89 constants
