# SPDX-License-Identifier: LicenseRef-NatsukiYamaguchi-Academic-NC-1.0
# Copyright (c) 2026 Natsuki Yamaguchi
"""Exact arithmetic used only for the finite experiment."""
BASE=1<<64

def oracle(name, args):
    if name=="R72_nonzero":
        value, = args
        return min(value,1)
    if name=="R72_addAlarm":
        x, y = args
        return int(x+y>=BASE)
    raise KeyError("unknown entry")
