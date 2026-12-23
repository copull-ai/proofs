# Testing a single high-word increment

A word with high half h lies between h·2^32 and (h+1)·2^32−1. For a candidate c below 2^32 the comparison c·2^32≤x is therefore equivalent to c≤h. With larger candidates the low 32 bits alone enter the shifted comparison. The scaled output is recorded modulo 2^64.

## Checkpoints

For high half 3 an increment of 1 from 2 passes. An increment of 2 leaves the value at 2.

C58_pellStepWord(12884901888, 2, 1) = 3

C58_pellStepWord(17179869183, 2, 1) = 3

C58_pellStepWord(12884901888, 2, 2) = 2
