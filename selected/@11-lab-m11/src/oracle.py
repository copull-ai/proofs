# SPDX-License-Identifier: LicenseRef-NatsukiYamaguchi-Academic-NC-1.0
# Copyright (c) 2026 Natsuki Yamaguchi
"""Exact arithmetic used only for the finite experiment."""
BASE=1<<64

def oracle(name, args):
    if name=="B52_key64":
        x, = args
        return x%7
    if name=="B52_op64":
        y, x = args
        return (4*y+x)%7
    if name=="B52_pull64":
        y, x = args
        return (4*x+4*(4*y+x)+y)%7
    raise KeyError("unknown entry")
