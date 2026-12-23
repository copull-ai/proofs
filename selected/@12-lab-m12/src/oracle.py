# SPDX-License-Identifier: LicenseRef-NatsukiYamaguchi-Academic-NC-1.0
# Copyright (c) 2026 Natsuki Yamaguchi
"""Exact arithmetic used only for the finite experiment."""
BASE=1<<64

def oracle(name, args):
    if name=="S57_group":
        index, = args
        return min(index//3,2)
    if name=="S57_label":
        index, = args
        return 2*min(index//3,2)+int(index in (0,5,8))
    if name=="S57_lift":
        s, r = args
        return int((s+r)%BASE>=5)
    raise KeyError("unknown entry")
