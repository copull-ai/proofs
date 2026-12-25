# Triples and a marker bit

Split nine positions into triples and reserve the low bit for selected positions.

## Experiment

Read the group and the marker separately.

Run ./verify.sh in the extracted directory on a POSIX host with an ISO C99 compiler (zero Python required). The number after u gives the unsigned bit width.

## By hand

Position 5 is in group 1. Its label is twice 1 plus 1, hence 3.

## Conditions

Positions run from 0 to 8. Positions 0, 5 and 8 carry the marker.

## Limits

Larger positions also map to the last group. Check the input range separately.

## Order and width

S57_group → lesson_s57_group(index u64) → u64

S57_label → lesson_s57_label(index u64) → u64

S57_lift → lesson_s57_lift(s u64, r u64) → u64

## Scope of replay

This independent worksheet compares C generated from an archived reference, the C99 exercise and Python integers on the inputs counted below. Rows are distinct within each function. Local replay compares the last two on a separate finite sample. The proof folder contains the original Lean sources. The file receipts/originals.json identifies both Lean 4.36 image checks. These proofs do not establish universal equivalence of the exercise code.

S57_group   ·   69648   ·   PhaseWitness.group

S57_label   ·   69648   ·   PhaseWitness.label

S57_lift   ·   4637   ·   PhaseWitness.lift
