# Two-speed fluxes and positivity

Balance mass, momentum and energy across split fluxes and check positive internal energy.

## Reproduce the update

For each speed u=v,w, the left and right numerators are (a∓u)r(1,u,u²). Add the right-going contribution from the left neighbor to the left-going one from the right, then divide by 2a.

With an ISO C99 compiler on a POSIX host (zero Python required), run ./verify.sh in the extracted folder. The replay checks saved cases and additional boundaries. This host experiment does not require Lean.

## A check by hand

For a of 4, weight 2 and speed 3 the mass numerators are 2 and 14, adding to 16.

## Assumptions

Use heat-capacity ratio 3 and step ratio 1/a with a>0. Give both speeds 0≤v<w≤a the same weight r>0 and require a+w<256. The third component is twice the total energy.

## Limits

Time balance requires all three conserved components to agree with the next input. Acoustic stability and requantization are separate.

## Functions and input order

Arguments and results are unsigned. The number gives the width in bits. Parentheses give argument order.

leftEnergy → copull_flux_west_energy(a u8, r u8, v u8) → u32

leftMass → copull_flux_west_mass(a u8, r u8, v u8) → u16

leftMomentum → copull_flux_west_momentum(a u8, r u8, v u8) → u32

rightEnergy → copull_flux_east_energy(a u8, r u8, v u8) → u32

rightMass → copull_flux_east_mass(a u8, r u8, v u8) → u16

rightMomentum → copull_flux_east_momentum(a u8, r u8, v u8) → u32

## What was checked

Find the Lean 4.36.0 source and the selected declarations under proof/. The theorems concern values under the stated assumptions. See receipts/ for the tested relation to the C99 code. Device numbers are column maxima from separately linked generated C entries. Hardware timing and convergence to a continuum are outside this result.

Lean 4.36.0  ·  SplitFlow  ·  143 constants
