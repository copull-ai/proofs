# SPDX-License-Identifier: LicenseRef-NatsukiYamaguchi-Academic-NC-1.0
# Copyright (c) 2026 Natsuki Yamaguchi
"""Exact arithmetic used only for the finite experiment."""
BASE=1<<64

def oracle(name, args):
    if name=="C68_arcBaseWord":
        k, = args
        return (2**k-1) if 2<=k<=31 else 0
    if name=="C68_arcGoalWord":
        k, = args
        return (2**(k+1)*(2**k-k-1)+k+1) if 2<=k<=31 else 0
    if name=="C68_arcLeftWord":
        k, = args
        return (2**(k+1)*(2**k-k-1)+2*k) if 2<=k<=31 else 0
    if name=="C68_arcRightWord":
        k, = args
        return 2**(k+1) if 2<=k<=31 else 0
    if name=="C69_pairKeyWord":
        index, side = args
        return index+31*side if index in range(1,32) and side<2 else 0
    if name=="C69_pairSwapWord":
        code, = args
        return int(code in range(32,63))
    if name=="C69_pairIndexWord":
        code, = args
        return 1+(code-1)%31 if 1<=code<=62 else 0
    raise KeyError("unknown entry")
