# SPDX-License-Identifier: LicenseRef-NatsukiYamaguchi-Academic-NC-1.0
# Copyright (c) 2026 Natsuki Yamaguchi
"""Exact arithmetic used only for the finite experiment."""
BASE=1<<64

def oracle(name, args):
    if name=="R65_cut":
        x, step = args
        return x-step*int(x>=step)
    if name=="R65_recover":
        x, = args
        return (128*x+224)//225
    raise KeyError("unknown entry")
