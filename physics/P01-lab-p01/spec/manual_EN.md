# Clipping and a weighted sum of squares

Track the changes in energy and enstrophy along a single sequence of capped amplitudes.

## Reproduce the update

Clip x and y to a and b. Compare the loss to the two weighted differences of squares. Each cap may change at each step.

With an ISO C99 compiler on a POSIX host (zero Python required), run ./verify.sh in the extracted folder. The replay checks saved cases and additional boundaries. This host experiment does not require Lean.

## A check by hand

Moving from 8,4 to 7,2 takes the first reading from 80 to 53 and the second from 128 to 65. Both use a step of 1/8.

## Assumptions

Read x² + k y² on nonnegative modes. For normalized wave numbers one and two, weights 1 and 4 give twice the energy and twice the enstrophy respectively.

## Limits

The heat interpretation requires one step s/q with q positive, q(x−a)=sx and q(y−b)=4sy. Sign reversals and mode coupling are excluded.

## Functions and input order

Arguments and results are unsigned. The number gives the width in bits. Parentheses give argument order.

capWord → copull_modal_cap(amplitude u8, cap u8) → u8

measureWord → copull_modal_measure(weight u8, low u8, high u8) → u32

## What was checked

Find the Lean 4.36.0 source and the selected declarations under proof/. The theorems concern values under the stated assumptions. See receipts/ for the tested relation to the C99 code. Device numbers are column maxima from separately linked generated C entries. Hardware timing and convergence to a continuum are outside this result.

Lean 4.36.0  ·  ModalHeat  ·  50 constants
