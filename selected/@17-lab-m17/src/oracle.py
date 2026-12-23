# SPDX-License-Identifier: LicenseRef-NatsukiYamaguchi-Academic-NC-1.0
# Copyright (c) 2026 Natsuki Yamaguchi
"""Exact arithmetic used only for the finite experiment."""
BASE=1<<64

def oracle(name, args):
    if name=="S58_top":
        x, = args
        return int(x>=2**63)
    if name=="S58_turn":
        x, = args
        return (2*x)%BASE
    if name=="S58_tick":
        j, = args
        return (j+1)%BASE
    if name=="S58_count":
        length, position = args
        return int(length-position>0)
    if name=="S58_undo":
        newpos, speed = args
        return int(newpos-speed<0)
    if name=="S58_middle":
        speed, step = args
        return int(2*step<speed)
    raise KeyError("unknown entry")
