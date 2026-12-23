# SPDX-License-Identifier: LicenseRef-NatsukiYamaguchi-Academic-NC-1.0
# Copyright (c) 2026 Natsuki Yamaguchi
"""Exact arithmetic used only for the finite experiment."""
BASE=1<<64

def oracle(name, args):
    if name=="S61_flip":
        bit, = args
        return 1-min(bit,1)
    if name=="S61_sum":
        left, right = args
        return (left+right)%BASE
    if name=="S61_same":
        left, right = args
        return int(abs(left-right)==0)
    if name=="S62_trit":
        x, = args
        return int(x in (0,1,2))
    if name=="S62_opp":
        x, = args
        return (3-x)%BASE if x else 0
    if name=="S62_equal":
        a, b = args
        return int(abs(a-b)==0)
    raise KeyError("unknown entry")
