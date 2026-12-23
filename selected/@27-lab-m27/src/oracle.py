# SPDX-License-Identifier: LicenseRef-NatsukiYamaguchi-Academic-NC-1.0
# Copyright (c) 2026 Natsuki Yamaguchi
"""Exact arithmetic used only for the finite experiment."""
BASE=1<<64

def oracle(name, args):
    if name=="C58_pellScaleWord":
        x, factor = args
        return (x*factor)%BASE
    if name=="C58_pellStepWord":
        x, prior, increment = args
        return ((prior+increment)%BASE) if (prior+increment)%(1<<32)<=x//(1<<32) else prior
    raise KeyError("unknown entry")
