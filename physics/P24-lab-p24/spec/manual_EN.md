# Tellegen’s theorem and nodal balance

Compute total branch power from net flows at the nodes. Find when the result vanishes for every potential.

## Reproduce the update

For each edge of the directed triangle subtract branchWord(0,0,i) from branchWord(a,b,i) in a wider signed type. Sum the resulting (a−b)i terms and repeat after raising one current by 1.

With an ISO C99 compiler on a POSIX host (zero Python required), run ./verify.sh in the extracted folder. The replay checks saved cases and additional boundaries. This host experiment does not require Lean.

## A check by hand

With potentials 4,1,0 and circulating current 2 the sum is 6+2−8=0. Raising the first current to 3 makes the sum 3.

## Assumptions

Count each node once. The voltage on an oriented branch is the source potential minus the destination potential. Outward flow is positive.

## Limits

Unique byte labels give at most 256 nodes. With unit capacitance and midpoint potentials, the accumulated balance uses twice the physical energy.

## Functions and input order

Arguments and results are unsigned. The number gives the width in bits. Parentheses give argument order.

branchWord → copull_circuit_branch(a u8, b u8, i u8) → u32

pointWord → copull_circuit_node(v u8, i u8) → u16

routeWord → copull_circuit_route(p u8, q u8, i u8) → u8

## What was checked

Find the Lean 4.36.0 source and the selected declarations under proof/. The theorems concern values under the stated assumptions. See receipts/ for the tested relation to the C99 code. Device numbers are column maxima from separately linked generated C entries. Hardware timing and convergence to a continuum are outside this result.

Lean 4.36.0  ·  Tellegen  ·  236 constants
