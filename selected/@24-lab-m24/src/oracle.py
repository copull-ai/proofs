# SPDX-License-Identifier: LicenseRef-NatsukiYamaguchi-Academic-NC-1.0
# Copyright (c) 2026 Natsuki Yamaguchi
"""Exact arithmetic used only for the finite experiment."""
BASE=1<<64

def oracle(name, args):
    if name=="B49_order64":
        first, second, t = args
        return int(t>=first)+int(t>=first+second)
    if name=="B49_requested64":
        first, second, slot = args
        return (first,second)[slot] if slot<2 else 0
    if name=="B50_count64":
        endpoint, count = args
        return int(endpoint+1==2*count)
    if name=="B50_mirror64":
        endpoint, position = args
        return max(endpoint-position,0)
    raise KeyError("unknown entry")
