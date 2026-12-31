# Heat exchange and the Carnot bound

Balance heat exchanges against a reference bath. Read the two-bath efficiency limit as an integer comparison.

## Reproduce the update

Keep the heat input x+y positive. Vary work and rejected heat and compare the products.

With an ISO C99 compiler on a POSIX host (zero Python required), run ./verify.sh in the extracted folder. The replay checks saved cases and additional boundaries. This host experiment does not require Lean.

## A check by hand

For c=3, d=2, x=2, y=3 both products equal 6 and the efficiency is 2/5. Increasing work to 3 at the same input violates the bound.

## Assumptions

Let c and c+d be the absolute temperatures, x the work and y the rejected heat. For c>0 and x+y>0, cx ≤ dy is equivalent to the efficiency bound.

## Limits

The proof assumes reversible reference engines, scaling, composition and the Kelvin–Planck principle. These premises must be justified for any apparatus.

## Functions and input order

Arguments and results are unsigned. The number gives the width in bits. Parentheses give argument order.

checkWord → copull_engine_bound(c u8, d u8, x u8, y u8) → u8

heatWord → copull_engine_input(x u8, y u8) → u16

pairWord → copull_engine_product(a u8, b u8) → u16

scaleWord → copull_engine_weight(a u8, b u8, t u8) → u32

## What was checked

Find the Lean 4.36.0 source and the selected declarations under proof/. The theorems concern values under the stated assumptions. See receipts/ for the tested relation to the C99 code. Device numbers are column maxima from separately linked generated C entries. Hardware timing and convergence to a continuum are outside this result.

Lean 4.36.0  ·  Engine  ·  99 constants
