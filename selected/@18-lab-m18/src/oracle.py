# SPDX-License-Identifier: LicenseRef-NatsukiYamaguchi-Academic-NC-1.0
# Copyright (c) 2026 Natsuki Yamaguchi
"""Exact arithmetic used only for the finite experiment."""
BASE=1<<64

def oracle(name, args):
    if name=="S59_contact":
        code, = args
        return int(code-1==0)
    if name=="S59_radius":
        s, z = args
        return int(z==s and z>0)
    if name=="S59_area":
        a, b = args
        return (a*b)%BASE
    raise KeyError("unknown entry")
