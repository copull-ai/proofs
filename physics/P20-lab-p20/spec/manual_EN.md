# A Jacobi level and a trapping box

Combine the rotating-frame energy balance with one-step displacement limits to bound a test body's path.

## Reproduce the update

Limit coordinate changes to 1,1,7. In the axial example, for each primary with successive distances r,s and k=4608, add sourceWord(k,s,r) and sourceWord(k,s,s). Sum both contributions and subtract speed squared.

With an ISO C99 compiler on a POSIX host (zero Python required), run ./verify.sh in the extracted folder. The replay checks saved cases and additional boundaries. This host experiment does not require Lean.

## A check by hand

On the axis, rest at z=7 gives distances 25. At z=0 with speed 672 both distances are 24 and the level is unchanged. The margin over the boundary bound is 114156.

## Assumptions

Assume the discrete gradient equations of the circular restricted three-body model with positive denominator and distances. The example uses primaries at x=±24, angular speed 35 and coefficients 2Gm=135475200 for each inverse-distance term.

## Limits

Start strictly inside the box with half widths 54,36,36. A step must not jump over the boundary region. Existence and uniqueness of an implicit step are outside the claim.

## Functions and input order

Arguments and results are unsigned. The number gives the width in bits. Parentheses give argument order.

sourceWord → copull_jacobi_source(k u16, r u8, s u8) → u32

speedWord → copull_jacobi_speed(v u16) → u32

spinWord → copull_jacobi_spin(w u8, x u8) → u32

## What was checked

Find the Lean 4.36.0 source and the selected declarations under proof/. The theorems concern values under the stated assumptions. See receipts/ for the tested relation to the C99 code. Device numbers are column maxima from separately linked generated C entries. Hardware timing and convergence to a continuum are outside this result.

Lean 4.36.0  ·  Jacobi  ·  246 constants
