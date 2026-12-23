# SPDX-License-Identifier: LicenseRef-NatsukiYamaguchi-Academic-NC-1.0
# Copyright (c) 2026 Natsuki Yamaguchi
"""Exact arithmetic used only for the finite experiment."""
BASE=1<<64

def oracle(name, args):
    if name=="C63_echoReadWord":
        hi, lo = args
        return min(1,hi)*(1+min(1,lo))
    if name=="C63_echoShareWord":
        left, right = args
        return (left*right)%BASE
    raise KeyError("unknown entry")
