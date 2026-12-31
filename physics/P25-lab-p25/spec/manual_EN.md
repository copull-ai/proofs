# Snell refraction and the critical angle

Distinguish transmission, grazing and total reflection across parallel interfaces without taking a square root.

## Reproduce the update

Stop if p=d initially. Otherwise Δ=m²d−n²p is positive for transmission, zero for grazing and stopping, or negative for total reflection. modeWord returns 0,1,2 respectively and marginWord returns the absolute value of Δ.

With an ISO C99 compiler on a POSIX host (zero Python required), run ./verify.sh in the extracted folder. The replay checks saved cases and additional boundaries. This host experiment does not require Lean.

## A check by hand

With n=3, m=2 and d=9, the values p=3,4,5 yield Δ=9,0,−9 respectively.

## Assumptions

Use positive indices n,m in a common unit for isotropic media. The angle θ to the normal has sin²θ=p/d with 0≤p≤d and d>0.

## Limits

The initial case p=d is already grazing and stops. Amplitudes, transmission factors, travel time and which boundary is reached next are separate questions.

## Functions and input order

Arguments and results are unsigned. The number gives the width in bits. Parentheses give argument order.

capacityWord → copull_optics_square(n u8, p u8) → u32

domainWord → copull_optics_domain(n u8, p u8, m u8, d u8) → u8

marginWord → copull_optics_gap(n u8, p u8, m u8, d u8) → u32

modeWord → copull_optics_mode(n u8, p u8, m u8, d u8) → u8

## What was checked

Find the Lean 4.36.0 source and the selected declarations under proof/. The theorems concern values under the stated assumptions. See receipts/ for the tested relation to the C99 code. Device numbers are column maxima from separately linked generated C entries. Hardware timing and convergence to a continuum are outside this result.

Lean 4.36.0  ·  Snell  ·  204 constants
