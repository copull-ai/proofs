# Detecting carry before addition

With maximum M, the headroom M−x is defined for every unsigned input x. The mathematical condition x+y>M is equivalent to y>M−x. Because the comparison is strict, exact saturation gives no carry. No operation needs the wrapped sum.

## Checkpoints

Adding 0 to the largest word gives no carry. Adding 1 sets the carry.

R72_addAlarm(18446744073709551615, 0) = 0

R72_addAlarm(18446744073709551615, 1) = 1
