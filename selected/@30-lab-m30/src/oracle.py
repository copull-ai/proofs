# SPDX-License-Identifier: LicenseRef-NatsukiYamaguchi-Academic-NC-1.0
# Copyright (c) 2026 Natsuki Yamaguchi
"""Exact arithmetic used only for the finite experiment."""
BASE=1<<64

def oracle(name, args):
    if name=="C64_duoMinusWord":
        y, value = args
        return (y-value)%BASE
    if name=="C64_duoPlusWord":
        y, value = args
        return (y+value)%BASE
    if name=="C64_duoUpperWord":
        low, second = args
        return (second-low)%(BASE-1)
    raise KeyError("unknown entry")
