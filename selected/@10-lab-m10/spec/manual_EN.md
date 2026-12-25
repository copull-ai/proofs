# Rising edges with two inhibits

Detect a change from zero to nonzero and admit it when both inhibits are clear.

## Experiment

Activate each inhibit separately. Compare detection with permission.

Run ./verify.sh in the extracted directory on a POSIX host with an ISO C99 compiler (zero Python required). The number after u gives the unsigned bit width.

## By hand

The transition from 0 to 7 is a rise. Either inhibit clears permission.

## Conditions

Pass two consecutive samples in time order.

## Limits

Short pulses between samples and asynchronous signals are excluded.

## Order and width

B55_critical64 → lesson_b55_critical64(before u64, after u64) → u64

B55_permit64 → lesson_b55_permit64(edge u64, shut_a u64, shut_b u64) → u64

## Scope of replay

This independent worksheet compares C generated from an archived reference, the C99 exercise and Python integers on the inputs counted below. Rows are distinct within each function. Local replay compares the last two on a separate finite sample. The proof folder contains the original Lean sources. The file receipts/originals.json identifies both Lean 4.36 image checks. These proofs do not establish universal equivalence of the exercise code.

B55_critical64   ·   4637   ·   ResilientCuts.critical64

B55_permit64   ·   5733   ·   ResilientCuts.permit64
