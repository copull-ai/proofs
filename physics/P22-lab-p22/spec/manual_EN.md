# Magnetic flux through a moving surface

Track magnetic flux and cross helicity as a material surface stretches. Compare the maps for the area vector and the field.

## Reproduce the update

Before dividing by the determinant, compare (Ab)·((cof A)a) with J(b·a).

With an ISO C99 compiler on a POSIX host (zero Python required), run ./verify.sh in the extracted folder. The replay checks saved cases and additional boundaries. This host experiment does not require Lean.

## A check by hand

For A=diag(2,1,1) and a=b=(1,0,0), the numerator is 2. Division by J=2 leaves flux 1.

## Assumptions

For deformation gradient A and J=det A>0, carry the area vector a to (cof A)a and the magnetic field b to Ab/J.

## Limits

Assume deformations consistent with ideal induction and equal reference cell volumes. For total cross helicity the proof uses a pulled-back impulse K×b+grad φ, a divergence-free reference field b and a closed grid.

## Functions and input order

Arguments and results are unsigned. The number gives the width in bits. Parentheses give argument order.

axialWord → copull_mhd_axial(z u8, w u8) → u16

minorWord → copull_mhd_minor(a u8, b u8, x u8, y u8) → u32

## What was checked

Find the Lean 4.36.0 source and the selected declarations under proof/. The theorems concern values under the stated assumptions. See receipts/ for the tested relation to the C99 code. Device numbers are column maxima from separately linked generated C entries. Hardware timing and convergence to a continuum are outside this result.

Lean 4.36.0  ·  Frozen  ·  286 constants
