# Direction of a stationary shock

Reverse a shock pair. Its three fluxes still match, yet the entropy test distinguishes the directions.

## Reproduce the update

Supply two triples of density, speed and scaled pressure. Compare fluxes and then reverse the order.

With an ISO C99 compiler on a POSIX host (zero Python required), run ./verify.sh in the extracted folder. The replay checks saved cases and additional boundaries. This host experiment does not require Lean.

## A check by hand

For (ρ,u,4p) equal to (1,2,2) and (2,1,10), the mass flux, four times the momentum flux and twice the energy flux give (2,18,12) on both sides. The indicator 4pu² rises from 8 to 10.

## Assumptions

Use a one-dimensional ideal gas with heat-capacity ratio 2, positive density and inflow speed in a single stationary frame. Store four times the pressure.

## Limits

A common positive mass flux is required. This test neither changes frames nor predicts shock formation.

## Functions and input order

Arguments and results are unsigned. The number gives the width in bits. Parentheses give argument order.

entropyWord → copull_shock_entropy(r u8, P u8, s u8, Q u8) → u8

heatWord → copull_shock_weight(P u8, u u8) → u32

massWord → copull_shock_mass(rho u8, u u8) → u16

powerWord → copull_shock_energy(rho u8, u u8, P u8) → u32

thrustWord → copull_shock_momentum(rho u8, u u8, P u8) → u32

## What was checked

Find the Lean 4.36.0 source and the selected declarations under proof/. The theorems concern values under the stated assumptions. See receipts/ for the tested relation to the C99 code. Device numbers are column maxima from separately linked generated C entries. Hardware timing and convergence to a continuum are outside this result.

Lean 4.36.0  ·  Shock  ·  80 constants
