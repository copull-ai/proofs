# SPDX-License-Identifier: LicenseRef-NatsukiYamaguchi-Academic-NC-1.0
# Copyright (c) 2026 Natsuki Yamaguchi
"""Exact arithmetic used only for the finite experiment."""
BASE=1<<64

def oracle(name, args):
    if name=="R71_clamp":
        value, limit = args
        return min(limit,value)
    if name=="R71_direct":
        n, ceiling = args
        return int(n+1<ceiling)
    raise KeyError("unknown entry")
