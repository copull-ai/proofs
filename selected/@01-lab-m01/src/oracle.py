# SPDX-License-Identifier: LicenseRef-NatsukiYamaguchi-Academic-NC-1.0
# Copyright (c) 2026 Natsuki Yamaguchi
"""Exact arithmetic used only for the finite experiment."""
BASE=1<<64

def oracle(name, args):
    if name=="R70_changes":
        before, after = args
        return int(abs(after-before)>0)
    if name=="R70_ready":
        position, = args
        return int(2*position<BASE)
    if name=="R70_gap":
        x, y = args
        return abs(x-y)
    if name=="R70_spend":
        x, y = args
        return y
    raise KeyError("unknown entry")
