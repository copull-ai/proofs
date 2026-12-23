# A 16-bit quotient bound

For positive d, the floor of n/d is below 65536 exactly when n is below 65536d. At the allowed upper endpoint the product is 2^48 and fits a 64-bit word. With d=0 the right side is zero and no unsigned input can pass.

## Checkpoints

A divisor of 3 admits 196607 and rejects 196608.

S56_validQuot(196607, 3) = 1

S56_validQuot(196608, 3) = 0

S56_validQuot(0, 0) = 0
