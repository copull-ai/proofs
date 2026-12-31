# Detailed balance and relative entropy

A changing transition matrix can preserve mass and contract relative entropy when each update has the same balancing weights.

## Reproduce the update

Check each pair and multiply the density-ratio numerator f by A. Accumulate each q in the denominator.

With an ISO C99 compiler on a POSIX host (zero Python required), run ./verify.sh in the extracted folder. The replay checks saved cases and additional boundaries. This host experiment does not require Lean.

## A check by hand

Start at 2,0 with weights 1,1 and both rows 1,1. The next numerators 2,2 divided by 2 give equal values 1,1.

## Assumptions

At each step every row of the nonnegative integer matrix A sums to q>0. Fixed nonnegative weights p satisfy pᵢAᵢⱼ=pⱼAⱼᵢ for every pair.

## Limits

The proof gives an integer inequality for ∏ fᵢ^(pᵢfᵢ). To read relative entropy use positive total weight and initial mass, omitting zero-weight terms. No convergence rate is claimed.

## Functions and input order

Arguments and results are unsigned. The number gives the width in bits. Parentheses give argument order.

flowWord → copull_markov_flow(p u8, a u8, x u8) → u32

termWord → copull_markov_term(a u8, x u8) → u16

testWord → copull_markov_balance(p u8, a u8, r u8, b u8) → u8

## What was checked

Find the Lean 4.36.0 source and the selected declarations under proof/. The theorems concern values under the stated assumptions. See receipts/ for the tested relation to the C99 code. Device numbers are column maxima from separately linked generated C entries. Hardware timing and convergence to a continuum are outside this result.

Lean 4.36.0  ·  ExchangeLaw  ·  175 constants
