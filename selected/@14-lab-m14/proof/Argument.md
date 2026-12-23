# Reversing the direction of transfer

Set A(a,b)=max(0,b−a). Reversing both order and direction computes the same difference with the same lower cut. The sum A(a,b)+A(b,a) is the absolute gap because at most one term is positive. Both strict-order flags are zero exactly at equality.

## Checkpoints

The pairs 2, 8 with direction 0 and 8, 2 with direction 1 both give 6.

B51_aim64(2, 8, 0) = 6

B51_aim64(8, 2, 1) = 6

B51_bit64(8, 8) = 0

B51_aim64(8, 8, 0) = 0
