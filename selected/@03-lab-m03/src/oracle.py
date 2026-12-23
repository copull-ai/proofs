# SPDX-License-Identifier: LicenseRef-NatsukiYamaguchi-Academic-NC-1.0
# Copyright (c) 2026 Natsuki Yamaguchi
"""Exact arithmetic used only for the finite experiment."""
BASE=1<<64

def oracle(name, args):
    if name=="B53_insert64":
        identical, edge, shared = args
        return int(max(identical,edge,shared)==0)
    if name=="B53_level64":
        exchange, left, right = args
        return left+int(bool(exchange))*(right-left)
    if name=="B53_fits64":
        source, sink, amount = args
        return int(max(0,source-sink)>=amount)
    if name=="B54_cost64":
        seen, length = args
        return (1-min(seen,1))*length
    if name=="B54_flag64":
        at_meter, prior = args
        return min(at_meter+prior,1)
    raise KeyError("unknown entry")
