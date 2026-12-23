# SPDX-License-Identifier: LicenseRef-NatsukiYamaguchi-Academic-NC-1.0
# Copyright (c) 2026 Natsuki Yamaguchi
edges={'termWord':[(1,3),(2,0),(255,254)],
       'flowWord':[(2,1,3),(1,2,3),(255,255,254)],
       'testWord':[(1,2,2,1),(1,2,3,1),(1,2,1,1),(1,0,1,2),(255,254,254,255),(255,255,254,255),(17,15,51,5)]}
def oracle(name,values):
    if name=='termWord':
        a,x=values
        return sum([a]*x)
    if name=='flowWord':
        p,a,x=values
        return sum([a*x]*p)
    if name=='testWord':
        p,a,r,b=values
        return int(p*a-r*b==0)
    raise ValueError(name)
