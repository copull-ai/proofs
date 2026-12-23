# SPDX-License-Identifier: LicenseRef-NatsukiYamaguchi-Academic-NC-1.0
# Copyright (c) 2026 Natsuki Yamaguchi
"""Exact arithmetic used only for the finite experiment."""
BASE=1<<64

def oracle(name, args):
    if name=="B55_critical64":
        before, after = args
        return int(after>0 and before==0)
    if name=="B55_permit64":
        edge, shut_a, shut_b = args
        return int(edge>0 and shut_a+shut_b==0)
    raise KeyError("unknown entry")
