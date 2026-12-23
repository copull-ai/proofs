# Switches and remaining distance

If the start a is below b, add b−a to a. The sum is b and therefore fits the word. Otherwise subtract a−b, which cannot exceed a. Equality gives gap zero in either description. Doubling a fits precisely when a is below 2^63.

## Checkpoints

From 9 to 4, the gap is 5. Subtracting 5 from 9 reaches 4.

R70_gap(9, 4) = 5

R70_spend(9, 4) = 4

R70_changes(9, 4) = 1

R70_ready(9223372036854775808) = 0
