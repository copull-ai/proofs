# Two-way scattering and power

Use one interface model to study impedance matching in a transmission line and reflection in an acoustic tube.

## Reproduce the update

Subtract each incident value from the common value. Compare the sums of squared amplitudes divided by local impedance.

With an ISO C99 compiler on a POSIX host (zero Python required), run ./verify.sh in the extracted folder. The replay checks saved cases and additional boundaries. This host experiment does not require Lean.

## A check by hand

For l=1, r=3 and inputs 4,0 the outputs are 2,6. The power balance is 16=4+12.

## Assumptions

Let l and r be positive real impedances and x,y the incident waves. Both sides share the value 2(rx+ly)/(l+r).

## Limits

The junction is linear, lossless and nondispersive, with equal round-trip delays. Passive ends require reflection magnitudes at most one. For acoustics use plane waves and equal cross sections.

## Functions and input order

Arguments and results are unsigned. The number gives the width in bits. Parentheses give argument order.

matchWord → copull_line_match(l u8, r u8) → u8

nodeWord → copull_line_junction(l u8, r u8, x u8, y u8) → u32

passiveWord → copull_line_passive(d u8, m u8) → u8

spanWord → copull_line_span(l u8, r u8, x u8) → u32

## What was checked

Find the Lean 4.36.0 source and the selected declarations under proof/. The theorems concern values under the stated assumptions. See receipts/ for the tested relation to the C99 code. Device numbers are column maxima from separately linked generated C entries. Hardware timing and convergence to a continuum are outside this result.

Lean 4.36.0  ·  Junction  ·  204 constants
