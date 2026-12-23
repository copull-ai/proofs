# SPDX-License-Identifier: LicenseRef-NatsukiYamaguchi-Academic-NC-1.0
# Copyright (c) 2026 Natsuki Yamaguchi
"""Exact arithmetic used only for the finite experiment."""
BASE=1<<64

def oracle(name, args):
    if name=="S56_validQuot":
        total, divisor = args
        return int(divisor<=2**32 and total<65536*divisor)
    if name=="S56_fitProduct":
        factor, digit = args
        return (factor*digit)%BASE
    raise KeyError("unknown entry")
