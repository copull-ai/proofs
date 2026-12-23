# SPDX-License-Identifier: LicenseRef-NatsukiYamaguchi-Academic-NC-1.0
# Copyright (c) 2026 Natsuki Yamaguchi
"""Exact arithmetic used only for the finite experiment."""
BASE=1<<64

def oracle(name, args):
    if name=="C66_lcmEvenWord":
        value, = args
        return 1-value%2
    if name=="C66_lcmBothWord":
        old, flag = args
        return int(old*flag==1)
    if name=="C66_lcmUpperWord":
        left, right = args
        return max(left,right)
    raise KeyError("unknown entry")
