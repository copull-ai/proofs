# The bit lost by doubling

Write x as h times 2^63 plus r with h a bit and 0≤r<2^63. The lower word after doubling is exactly 2r. Halving that even value and restoring the saved h thus determines x. The inputs zero and 2^63 prove that the lower word cannot suffice.

## Checkpoints

Both yield low word zero. Their saved bits are 0 and 1.

S58_turn(0) = 0

S58_turn(9223372036854775808) = 0

S58_top(0) = 0

S58_top(9223372036854775808) = 1
