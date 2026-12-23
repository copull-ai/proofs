# SPDX-License-Identifier: LicenseRef-NatsukiYamaguchi-Academic-NC-1.0
# Copyright (c) 2026 Natsuki Yamaguchi
def oracle(name, args):
    if name=='projectWord': return sum(args)
    if name=='pressureWord':
        a,b=args
        return 2*a+b
    if name=='pickWord':
        c,a,b=args
        return (a,b)[int(c>0)]
    raise ValueError(name)
edges={
    'projectWord':[(8,2,1),(2,8,1),(1,8,2),(255,255,1),(254,1,1),(0,128,127),(85,85,85)],
    'pressureWord':[(1,2),(8,1),(2,8),(255,254),(254,255),(128,0),(127,2)],
    'pickWord':[(0,8,2),(1,8,2),(2,8,2),(0,1,0),(0,254,255),(255,254,255),(0,71,71)]
}
