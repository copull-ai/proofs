# One step below a ceiling

When n is at least c, the proposed value n+1 cannot be below c. In the remaining branch the nonnegative gap c−n is exact. It exceeds one precisely when n+1 is below c. The implementation therefore need never form an overflowing successor.

## Checkpoints

A ceiling of 9 admits 7 and stops 8.

R71_direct(7, 9) = 1

R71_direct(8, 9) = 0

R71_clamp(10, 9) = 9
