# SPDX-License-Identifier: LicenseRef-NatsukiYamaguchi-Academic-NC-1.0
# Copyright (c) 2026 Natsuki Yamaguchi
"""Exact arithmetic used only for the finite experiment."""
BASE=1<<64

def oracle(name, args):
    if name=="B58_spill64":
        x, y = args
        return (x+y)>>64
    if name=="B58_payload64":
        x, y, carry = args
        return (x+y+carry)%BASE
    if name=="B59_payload64":
        x, y, carry = args
        return (x+y+carry)%BASE
    if name=="B59_reverse64":
        value, x, carry = args
        return (value-(x+carry))%BASE
    raise KeyError("unknown entry")
