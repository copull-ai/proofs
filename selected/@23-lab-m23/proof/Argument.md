# Counting square shells

A new row has r+1 positions and a new column contributes another r after excluding the shared corner. The total is 2r+1, the difference of consecutive squares. Computing this difference by doubling and adding one preserves the same residue modulo 2^64.

## Checkpoints

Growing a square from side 3 to 4 adds 16 minus 9, or 7 sites.

C62_areaTipWord(3) = 7

C62_areaRowWord(3, 2) = 10
