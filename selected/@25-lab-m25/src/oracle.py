# SPDX-License-Identifier: LicenseRef-NatsukiYamaguchi-Academic-NC-1.0
# Copyright (c) 2026 Natsuki Yamaguchi
"""Exact arithmetic used only for the finite experiment."""
BASE=1<<64

def oracle(name, args):
    if name=="C65_chainHitWord":
        threshold, score = args
        return int(score-threshold>=0)
    if name=="C65_chainFreeWord":
        threshold, score = args
        return max(threshold-score,0)
    if name=="C65_chainJoinWord":
        seen, hit = args
        return hit if seen==0 else 1
    raise KeyError("unknown entry")
