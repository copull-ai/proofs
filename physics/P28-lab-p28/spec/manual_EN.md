# Amplitude damping with an auxiliary system

Track the retained amplitude and the probability moved by the two branches. Check the marginal state of the auxiliary system.

## Reproduce the update

Use (u²−v²)/d for the residual amplitude and (2uv)²/d² for the transition probability. Multiply the weight by d².

With an ISO C99 compiler on a POSIX host (zero Python required), run ./verify.sh in the extracted folder. The replay checks saved cases and additional boundaries. This host experiment does not require Lean.

## A check by hand

For u=2 and v=1 the upper level transfers 16/25 and retains 9/25.

## Assumptions

In each two-level block take d=u²+v²>0. Inputs are supplied as finite sums of outer products with arbitrary auxiliary indices.

## Limits

The integral outer-product representation is an assumption. A zero retained amplitude erases off-diagonal information.

## Functions and input order

Arguments and results are unsigned. The number gives the width in bits. Parentheses give argument order.

armWord → copull_relax_arm(u u8, x u8) → u32

decayWord → copull_relax_decay(u u8, v u8, x u8) → u32

scaleWord → copull_relax_scale(u u8, v u8, x u8) → u32

## What was checked

Find the Lean 4.36.0 source and the selected declarations under proof/. The theorems concern values under the stated assumptions. See receipts/ for the tested relation to the C99 code. Device numbers are column maxima from separately linked generated C entries. Hardware timing and convergence to a continuum are outside this result.

Lean 4.36.0  ·  Relax  ·  227 constants
