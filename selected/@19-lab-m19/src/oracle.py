# SPDX-License-Identifier: LicenseRef-NatsukiYamaguchi-Academic-NC-1.0
# Copyright (c) 2026 Natsuki Yamaguchi
"""Exact arithmetic used only for the finite experiment."""
BASE=1<<64

def oracle(name, args):
    if name=="S60_digit":
        x, = args
        return int(x in range(7))
    if name=="S60_disjoint":
        distance, = args
        return int(distance in (2,3,4,5))
    if name=="S60_encode":
        x, digit = args
        return (7*x+digit)%BASE
    raise KeyError("unknown entry")
