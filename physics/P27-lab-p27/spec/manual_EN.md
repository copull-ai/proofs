# Probability and current at two sites

Match a loss at one site to a flow into the other and track the complex inner product.

## Reproduce the update

Set t=d²−a²−b², r=2da, s=2db and D=d²+a²+b². Update the complex amplitudes x,y to ((t−ir)x−isy, (t+ir)y−isx)/D.

With an ISO C99 compiler on a POSIX host (zero Python required), run ./verify.sh in the extracted folder. The replay checks saved cases and additional boundaries. This host experiment does not require Lean.

## A check by hand

One step at d=b=1, a=0 maps the amplitudes (1,0) to (0,−i).

## Assumptions

Use a real symmetric traceless Hamiltonian fixed within each step. The scaled coefficients are a/d and b/d with d>0.

## Limits

Probabilities alone do not recover phase. Continuous-time phase accuracy is outside the result.

## Functions and input order

Arguments and results are unsigned. The number gives the width in bits. Parentheses give argument order.

radiusWord → copull_dimer_radius(d u8, a u8, b u8) → u32

squareWord → copull_dimer_square(a u8, x u8) → u32

transferWord → copull_dimer_transfer(d u8, b u8, x u8) → u32

## What was checked

Find the Lean 4.36.0 source and the selected declarations under proof/. The theorems concern values under the stated assumptions. See receipts/ for the tested relation to the C99 code. Device numbers are column maxima from separately linked generated C entries. Hardware timing and convergence to a continuum are outside this result.

Lean 4.36.0  ·  Dimer  ·  197 constants
