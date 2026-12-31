# A discrete H theorem for four directions

Turn an opposite pair at one site. Check that mass and momentum stay fixed and discrete H cannot increase.

## Reproduce the update

Compare the integer products ∏ fᶠ before and after the collision, taking zero to the power zero as one.

With an ISO C99 compiler on a POSIX host (zero Python required), run ./verify.sh in the extracted folder. The replay checks saved cases and additional boundaries. This host experiment does not require Lean.

## A check by hand

The move 2,2,0,0 to 1,1,1,1 keeps particle count 4 and momentum zero. The product falls from 16 to 1.

## Assumptions

The four byte counts describe equal masses. Transfer only if both donors hold at least 2, both recipients are below 255 and (a−1)(b−1) ≥ (c+1)(d+1).

## Limits

A local collision with equal weights. The product test is sufficient. Streaming and general relaxation dynamics are outside the claim.

## Functions and input order

Arguments and results are unsigned. The number gives the width in bits. Parentheses give argument order.

creditWord → copull_lattice_credit(x u8) → u8

debitWord → copull_lattice_debit(x u8) → u8

gateWord → copull_lattice_gate(a u8, b u8, c u8, d u8) → u8

massWord → copull_lattice_mass(a u8, b u8, c u8, d u8) → u16

pairWord → copull_lattice_pair(x u8, y u8) → u16

## What was checked

Find the Lean 4.36.0 source and the selected declarations under proof/. The theorems concern values under the stated assumptions. See receipts/ for the tested relation to the C99 code. Device numbers are column maxima from separately linked generated C entries. Hardware timing and convergence to a continuum are outside this result.

Lean 4.36.0  ·  GasLattice  ·  107 constants
