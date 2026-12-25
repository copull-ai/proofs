# Quadratic bounds on a lattice cell

Bound a monotone quadratic on a cell by evaluating opposite corners and applying a cap.

## Experiment

Select the lower corner and increment all three coordinates by one for the opposite corner.

Run ./verify.sh in the extracted directory on a POSIX host with an ISO C99 compiler (zero Python required). The number after u gives the unsigned bit width.

## By hand

The origin gives 0. The opposite corner gives 28 plus 10 plus 10, or 48.

## Conditions

Coordinates are nonnegative. The weights are 28, 10 and 10. The cap is 33501.

## Limits

This comparison gives no trajectory enclosure for a continuous Lorenz flow.

## Order and width

L20_sample16 → lesson_l20_sample16(x u16, y u16, z u16) → u16

L20_upperSample16 → lesson_l20_upperSample16(x u16, y u16, z u16) → u16

## Scope of replay

This independent worksheet compares C generated from an archived reference, the C99 exercise and Python integers on the inputs counted below. Rows are distinct within each function. Local replay compares the last two on a separate finite sample. The proof folder contains the original Lean sources. The file receipts/originals.json identifies both Lean 4.36 image checks. These proofs do not establish universal equivalence of the exercise code.

L20_sample16   ·   5551   ·   Lorenz.Sensor.sample16

L20_upperSample16   ·   5551   ·   Lorenz.Sensor.upperSample16
