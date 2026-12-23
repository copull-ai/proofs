# Remembering a threshold hit

For score x and threshold T the deficit max(0,T−x) vanishes exactly at x≥T. On binary inputs the update is logical OR. Induction on the number of samples shows that the saved bit equals one exactly when some sample so far has reached T.

## Checkpoints

Reading 7 against a threshold of 7 sets the bit. A subsequent 6 leaves it set.

C65_chainHitWord(7, 7) = 1

C65_chainHitWord(7, 6) = 0

C65_chainFreeWord(7, 6) = 1

C65_chainJoinWord(1, 0) = 1
