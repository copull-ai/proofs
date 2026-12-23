# SPDX-License-Identifier: LicenseRef-NatsukiYamaguchi-Academic-NC-1.0
# Copyright (c) 2026 Natsuki Yamaguchi
"""Exact arithmetic used only for the finite experiment."""
BASE=1<<64
def donate(a,b,q):
    return q if a-b>=q else 0

def oracle(name, args):
    if name=="B51_bit64":
        a, b = args
        return int(b-a>0)
    if name=="B51_aim64":
        a, b, direction = args
        return max(0,(a-b) if direction else (b-a))
    if name=="B51_emit64":
        a, b, step = args
        return int(a-donate(a,b,step)+donate(b,a,step)<b-donate(b,a,step)+donate(a,b,step))
    raise KeyError("unknown entry")
