# SPDX-License-Identifier: LicenseRef-NatsukiYamaguchi-Academic-NC-1.0
# Copyright (c) 2026 Natsuki Yamaguchi
"""Exact arithmetic used only for the finite experiment."""
BASE=1<<64

def oracle(name, args):
    if name=="B57_received64":
        initial, final = args
        return max(final-initial,0)
    if name=="B57_surpass64":
        initial, final, limit = args
        return int(final>initial+limit)
    raise KeyError("unknown entry")
