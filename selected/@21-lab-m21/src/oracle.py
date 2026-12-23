# SPDX-License-Identifier: LicenseRef-NatsukiYamaguchi-Academic-NC-1.0
# Copyright (c) 2026 Natsuki Yamaguchi
"""Exact arithmetic used only for the finite experiment."""
BASE=1<<64
def score(x,y,z):
    return min(33501,28*x*x+10*y*y+10*z*z)

def oracle(name, args):
    if name=="L20_sample16":
        x, y, z = args
        return score(x,y,z)
    if name=="L20_upperSample16":
        x, y, z = args
        return score(x+1,y+1,z+1)
    raise KeyError("unknown entry")
