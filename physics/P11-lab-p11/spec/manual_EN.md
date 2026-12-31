# Heat on a periodic grid

Follow a three-point heat update. Identify when it preserves total heat while keeping temperatures inside their initial range.

## Reproduce the update

Cycle the expression over three sites. Check the sum of numerators against q times the old sum.

With an ISO C99 compiler on a POSIX host (zero Python required), run ./verify.sh in the extracted folder. The replay checks saved cases and additional boundaries. This host experiment does not require Lean.

## A check by hand

With k=1, c=2 and values 0,8,0 the numerators are 8,16,8. Dividing by 4 gives 2,4,2 with sum 8.

## Assumptions

Cells on a ring have equal heat capacities. Use common nonnegative weights k and c and a positive q = 2k + c. The numerator is k(l+r)+cx.

## Limits

No heat sources. Index i at step t represents physical site i+t. The 40-bit cell entry was checked by sampling and polynomial comparison.

## Functions and input order

Arguments and results are unsigned. The number gives the width in bits. Parentheses give argument order.

cellWord → copull_thermal_cell(k u8, c u8, left u8, center u8, right u8) → u32

guardWord → copull_thermal_bound(q u16, k u8) → u8

massWord → copull_thermal_weight(k u8, c u8) → u16

## What was checked

Find the Lean 4.36.0 source and the selected declarations under proof/. The theorems concern values under the stated assumptions. See receipts/ for the tested relation to the C99 code. Device numbers are column maxima from separately linked generated C entries. Hardware timing and convergence to a continuum are outside this result.

Lean 4.36.0  ·  Thermal  ·  93 constants
