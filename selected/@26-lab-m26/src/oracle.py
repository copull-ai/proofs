# SPDX-License-Identifier: LicenseRef-NatsukiYamaguchi-Academic-NC-1.0
# Copyright (c) 2026 Natsuki Yamaguchi
"""Exact arithmetic used only for the finite experiment."""
BASE=1<<64

def oracle(name, args):
    if name=="C59_wilsonAdvanceWord":
        carry, = args
        return (carry*256)%BASE
    if name=="C59_wilsonCursorWord":
        bound, cursor = args
        return cursor+int(cursor+1<bound)
    if name=="C60_rootSpanWord":
        bound, radius = args
        return int(1<bound and radius<bound and (radius+1)**2>bound)
    raise KeyError("unknown entry")
