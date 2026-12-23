# Two rows of reversible keys

The intervals 1 through 31 and 32 through 62 are disjoint. Subtracting 31 only in the second interval recovers the original position. For invalid keys the decoder returns zero for the position. The auxiliary power expressions require the exponent to lie between 2 and 31.

## Checkpoints

The second row starts at 1 plus 31, or 32.

C69_pairKeyWord(1, 1) = 32

C69_pairIndexWord(32) = 1

C69_pairIndexWord(31) = 31

C69_pairSwapWord(32) = 1

C69_pairIndexWord(63) = 0
