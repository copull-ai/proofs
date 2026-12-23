# Triples and a marker bit

On positions 0 through 8 write the label as 2g+b, with group g and indicator b. Its parity recovers b and integer halving recovers g. Two unmarked positions in one group share the label, so no inverse to the full input position exists.

## Checkpoints

Position 5 is in group 1. Its label is twice 1 plus 1, hence 3.

S57_group(5) = 1

S57_label(5) = 3

S57_label(4) = 2

S57_label(3) = 2
