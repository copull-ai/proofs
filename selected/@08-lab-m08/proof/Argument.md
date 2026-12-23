# Reversing a word sum

Let B be 2^64. If v is the remainder of x+y+c modulo B, subtracting x and c gives the residue of y. Since the original y belongs to [0,B), this determines y. The separate comparison x>B−1−y characterizes overflow of x+y alone.

## Checkpoints

The largest word plus 1 gives 0 with carry 1.

B58_spill64(18446744073709551615, 1) = 1

B59_payload64(18446744073709551615, 1, 0) = 0

B59_reverse64(0, 18446744073709551615, 0) = 1
