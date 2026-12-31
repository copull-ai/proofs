# Péclet threshold and amplification

Compare the condition for bounded Fourier modes with the condition that nonnegative data stay nonnegative.

## Reproduce the update

Take x,y,z from upstream to downstream. Subtract 2dy+vz from the sumWord output (d+v)x+qy+dz in a wider signed type, then divide by q.

With an ISO C99 compiler on a POSIX host (zero Python required), run ./verify.sh in the extracted folder. The replay checks saved cases and additional boundaries. This host experiment does not require Lean.

## A check by hand

With q=9, d=2, v=3 the identity qd=2v² holds. Put one downstream and zero elsewhere to get numerator −1.

## Assumptions

On a uniform grid take q>0 and nonnegative diffusion d and transport v. Monotonicity requires q≥2d and d≥v. Gain is at most one for every rationally parametrized mode exactly when q≥2d and qd≥2v².

## Limits

One explicit step. The sumWord inputs total 48 bits and the result is 32 bits. Checks used sampled executions and polynomial comparison. The mode bound alone gives no maximum principle.

## Functions and input order

Arguments and results are unsigned. The number gives the width in bits. Parentheses give argument order.

modeWord → copull_transport_mode(q u8, d u8, v u8) → u8

orderWord → copull_transport_monotone(q u8, d u8, v u8) → u8

sumWord → copull_transport_sum(q u8, d u8, v u8, x u8, y u8, z u8) → u32

## What was checked

Find the Lean 4.36.0 source and the selected declarations under proof/. The theorems concern values under the stated assumptions. See receipts/ for the tested relation to the C99 code. Device numbers are column maxima from separately linked generated C entries. Hardware timing and convergence to a continuum are outside this result.

Lean 4.36.0  ·  Transport  ·  114 constants
