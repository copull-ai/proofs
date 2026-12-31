# Expansion fans and vacuum

Read two characteristics at the same point and locate the first zero of the density.

## Reproduce the update

At time t>0 clip position x to [ta,tb] and [tc,td] to get A and B. Density is (B−A)/(2t) and velocity is (A+B)/(2t). The functions return the numerators.

With an ISO C99 compiler on a POSIX host (zero Python required), run ./verify.sh in the extracted folder. The replay checks saved cases and additional boundaries. This host experiment does not require Lean.

## A check by hand

The fans from 1 to 4 and 4 to 7 coincide at time 3 and position 12. Density vanishes there.

## Assumptions

Pressure is one third of density cubed. Use t>0, x≥0 and fan endpoints 0≤a≤b, 0≤c≤d with a<c and b<d.

## Limits

The result covers sampled fans and admissible characteristics. Existence and uniqueness of general weak solutions, unique velocity in vacuum and derivatives at fan endpoints are outside its scope.

## Functions and input order

Arguments and results are unsigned. The number gives the width in bits. Parentheses give argument order.

densityWord → copull_fan_density(a u16, b u16) → u16

lowerWord → copull_fan_lower(lower u16, x u16) → u16

scaleWord → copull_fan_scale(t u8, invariant u8) → u16

slopeWord → copull_fan_slope(a u16, b u16) → u8

upperWord → copull_fan_upper(upper u16, x u16) → u16

velocityWord → copull_fan_velocity(a u16, b u16) → u32

## What was checked

Find the Lean 4.36.0 source and the selected declarations under proof/. The theorems concern values under the stated assumptions. See receipts/ for the tested relation to the C99 code. Device numbers are column maxima from separately linked generated C entries. Hardware timing and convergence to a continuum are outside this result.

Lean 4.36.0  ·  Isentrope  ·  83 constants
