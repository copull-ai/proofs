# Neighboring moduli

Let M=2^64−1. If the second input is at least the first, the difference is in [0,M]. Map the endpoint M to zero. Otherwise write d for the positive reversed difference. Then M−d belongs to [0,M) and represents the negative difference modulo M, including the case d=M.

## Checkpoints

The largest word minus zero stays unchanged under word subtraction. The smaller modulus gives zero.

C64_duoUpperWord(0, 18446744073709551615) = 0

C64_duoMinusWord(18446744073709551615, 0) = 18446744073709551615

C64_duoUpperWord(1, 0) = 18446744073709551614
