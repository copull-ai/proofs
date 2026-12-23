# SPDX-License-Identifier: LicenseRef-NatsukiYamaguchi-Academic-NC-1.0
# Copyright (c) 2026 Natsuki Yamaguchi
"""Exact arithmetic used only for the finite experiment."""
BASE=1<<64

def oracle(name, args):
    if name=="C61_vietaFirstWord":
        phase, scale, a, b = args
        return (scale*a-b)%BASE if phase==2 else a
    if name=="C61_vietaSecondWord":
        phase, a, b = args
        return (b,a)[int(phase==2)]
    if name=="C61_vietaReverseWord":
        scale, a, b = args
        return (scale*b-a)%BASE
    raise KeyError("unknown entry")
