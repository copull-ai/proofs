# Flux and power on a Yee mesh

Stagger the electric and magnetic fields. Track magnetic divergence and account for work by currents.

## Reproduce the update

Compute W=dE+h(curl⁻B−J). Use dW and d²B−h curl⁺W as numerators and multiply the common denominator by d².

With an ISO C99 compiler on a POSIX host (zero Python required), run ./verify.sh in the extracted folder. The replay checks saved cases and additional boundaries. This host experiment does not require Lean.

## A check by hand

At d=2 and h=1 the divergence numerator scales by four. A zero value remains zero.

## Assumptions

Unit permittivity, permeability and spacing. Take step h/d with d>0. Flux preservation uses commuting shifts. The total balance needs a closed cell list.

## Limits

The stored quantity includes a product of magnetic fields at adjacent half steps. Positivity and step stability are outside the result. C99 processes individual digits.

## Functions and input order

Arguments and results are unsigned. The number gives the width in bits. Parentheses give argument order.

ampWord → copull_yee_drive(d u8, h u8, e u8, j u8) → u32

curlWord → copull_yee_curl(h u8, a u8, b u8) → u32

## What was checked

Find the Lean 4.36.0 source and the selected declarations under proof/. The theorems concern values under the stated assumptions. See receipts/ for the tested relation to the C99 code. Device numbers are column maxima from separately linked generated C entries. Hardware timing and convergence to a continuum are outside this result.

Lean 4.36.0  ·  Yee  ·  238 constants
