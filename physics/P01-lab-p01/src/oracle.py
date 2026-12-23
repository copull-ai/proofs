# SPDX-License-Identifier: LicenseRef-NatsukiYamaguchi-Academic-NC-1.0
# Copyright (c) 2026 Natsuki Yamaguchi
def oracle(name, args):
    if name == 'capWord':
        return min(args)
    if name == 'measureWord':
        k,x,y = args
        return x**2 + k*y**2
    raise ValueError(name)
edges={
    'capWord': [(255,0),(0,255),(254,255),(255,254),(255,255),(8,7),(4,2)],
    'measureWord': [(1,8,4),(1,7,2),(4,8,4),(4,7,2),(4,255,255),(1,255,255),(255,255,255),(0,255,0),(0,255,255)]
}
