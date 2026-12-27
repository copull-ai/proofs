# Ceiling at a ratio of 128 to 225

Divide 128x into 225q+r with 0≤r<225 in the natural numbers. The smallest covering count is q at r=0 and q+1 otherwise. Adding 224 before taking the integer quotient realizes precisely those cases. The C99 reference stores the exact product in two 64-bit words and performs integer division on that value.

## Checkpoints

Input 3 gives target 384. The first covering multiple of 225 is 450, so the result is 2.

R65_recover(3) = 2

R65_recover(225) = 128

R65_cut(7, 4) = 3
