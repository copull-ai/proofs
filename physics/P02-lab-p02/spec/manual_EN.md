# Circulation and helicity on two loops

Follow a pair of cycles that share a return edge. Check which edge updates preserve both periods.

## Reproduce the update

Accept X,Y,Z only if x+p=X+q, y+p=Y+q and z+q=Z+p. Retain the old edges otherwise.

With an ISO C99 compiler on a POSIX host (zero Python required), run ./verify.sh in the extracted folder. The replay checks saved cases and additional boundaries. This host experiment does not require Lean.

## A check by hand

With p=5 and q=2, the move from 1,3,7 to 4,6,4 preserves periods 8 and 10 and helicity 160. Replacing the final 4 by 5 fails.

## Assumptions

The periods are x+z and y+z. With the discrete curl obtained by exchanging the two periods and lifting back to edges, helicity is twice their product.

## Limits

The pairing is specific to these two fixed loops. Helicity alone does not determine the two periods.

## Functions and input order

Arguments and results are unsigned. The number gives the width in bits. Parentheses give argument order.

checkWord → copull_kelvin_check(old u8, p u8, proposal u8, q u8) → u8

helicityWord → copull_kelvin_helicity(x u8, y u8, z u8) → u32

periodWord → copull_kelvin_period(forward u8, back u8) → u32

## What was checked

Find the Lean 4.36.0 source and the selected declarations under proof/. The theorems concern values under the stated assumptions. See receipts/ for the tested relation to the C99 code. Device numbers are column maxima from separately linked generated C entries. Hardware timing and convergence to a continuum are outside this result.

Lean 4.36.0  ·  LinkedLoops  ·  67 constants
