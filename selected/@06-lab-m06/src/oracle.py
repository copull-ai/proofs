# SPDX-License-Identifier: LicenseRef-NatsukiYamaguchi-Academic-NC-1.0
# Copyright (c) 2026 Natsuki Yamaguchi
"""Exact arithmetic used only for the finite experiment."""
BASE=1<<64

def oracle(name, args):
    if name=="B56_rise64":
        before, after = args
        return max(0,after-before)
    if name=="B56_triple64":
        a, b, c = args
        return int(min(a,b,c)>0)
    raise KeyError("unknown entry")
