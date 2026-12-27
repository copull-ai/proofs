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

The counts below come from the archived comparison of generated C, the C99 exercise and an integer reference. Each function counts distinct inputs. Local replay compares the exercise with a C99 integer reference on a separate finite sample. The two Lean 4.36.0 image records in receipts/originals.json refer to the archived sources before editorial changes. The proofs concern the Lean sources. Sample tests do not establish C99 equivalence for all inputs.

S57_group   ·   69648   ·   PhaseWitness.group

S57_label   ·   69648   ·   PhaseWitness.label

S57_lift   ·   4637   ·   PhaseWitness.lift
