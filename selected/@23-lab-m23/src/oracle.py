# SPDX-License-Identifier: LicenseRef-NatsukiYamaguchi-Academic-NC-1.0
# Copyright (c) 2026 Natsuki Yamaguchi
"""Exact arithmetic used only for the finite experiment."""
BASE=1<<64

def oracle(name, args):
    if name=="C62_areaTipWord":
        radius, = args
        return ((radius+1)**2-radius**2)%BASE
    if name=="C62_areaRowWord":
        r, m = args
        return (r*r+m-1 if r>=m else m*m-m+r)%BASE
    raise KeyError("unknown entry")
