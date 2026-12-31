# A one-step vorticity threshold

Use two readings to determine whether every admissible next value stays within twice the current peak.

## Reproduce the update

Encode a positive q as q−1. For a common q, retain the maximum of each hW and the previous peak.

With an ISO C99 compiler on a POSIX host (zero Python required), run ./verify.sh in the extracted folder. The replay checks saved cases and additional boundaries. This host experiment does not require Lean.

## A check by hand

At W=4 and q=12, step h=3 gives numerator 96. Increasing h to 4 gives 112, above the doubling limit 96.

## Assumptions

Let W be the larger of two simultaneous magnitudes. Every integer numerator 0≤z≤qW+hW² satisfies z≤2qW exactly when hW≤q. Include all z, even those indivisible by q.

## Limits

Two samples need not capture a spatial maximum. Growth is assumed bounded as stated. This test does not decide singularity formation.

## Functions and input order

Arguments and results are unsigned. The number gives the width in bits. Parentheses give argument order.

growthWord → copull_vortex_growth(omega u8, step u8, scale_minus_one u16) → u32

maximumWord → copull_vortex_maximum(x u8, y u8) → u8

observeWord → copull_vortex_observe(peak u16, omega u8, step u8) → u16

safeWord → copull_vortex_safe(peak u16, scale_minus_one u16) → u8

## What was checked

Find the Lean 4.36.0 source and the selected declarations under proof/. The theorems concern values under the stated assumptions. See receipts/ for the tested relation to the C99 code. Device numbers are column maxima from separately linked generated C entries. Hardware timing and convergence to a continuum are outside this result.

Lean 4.36.0  ·  VortexClock  ·  51 constants
