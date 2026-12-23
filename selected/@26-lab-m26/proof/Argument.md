# A span test without a square root

For radius at least 2^32−1, the next mathematical square is at least 2^64. It exceeds every admissible word bound. For smaller radii the square fits exactly. These two branches implement the strict comparison while avoiding an overflowing product.

## Checkpoints

Candidate 3 has next square 16. The test passes at 15 and fails at 16.

C60_rootSpanWord(15, 3) = 1

C60_rootSpanWord(16, 3) = 0

C60_rootSpanWord(18446744073709551615, 4294967295) = 1
