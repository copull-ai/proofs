# Rising edges with two inhibits

Normalize a sample by testing whether it differs from zero. The conjunction of the negated old bit and the new bit is true on only one ordered bit pair. Conjunction with the complements of both inhibit bits preserves that event in exactly the clear case.

## Checkpoints

The transition from 0 to 7 is a rise. Either inhibit clears permission.

B55_critical64(0, 7) = 1

B55_permit64(1, 0, 0) = 1

B55_permit64(1, 0, 1) = 0

B55_permit64(1, 1, 0) = 0
