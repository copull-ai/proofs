# Appending a base-seven digit

For 0≤d<7, Euclidean division of 7x+d by seven returns quotient x and remainder d. The interpretation applies while the product plus digit fits the word. At d=7 the pair x,7 would have the same encoded value as x+1,0, which explains the upper digit boundary.

## Checkpoints

Appending digit 6 to value 5 gives 41. Digit 7 is invalid.

S60_digit(6) = 1

S60_digit(7) = 0

S60_encode(5, 6) = 41

S60_disjoint(5) = 1

S60_disjoint(6) = 0
