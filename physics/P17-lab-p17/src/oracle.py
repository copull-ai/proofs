# SPDX-License-Identifier: LicenseRef-NatsukiYamaguchi-Academic-NC-1.0
# Copyright (c) 2026 Natsuki Yamaguchi
edges={k:[(0,255),(1,2),(127,253),(127,254),(127,255),(128,255),(255,254),(255,128),(2,1)] for k in ('carryWord','radialWord')}
edges['forceWord']=[(1,2,0,1),(255,255,255,254),(0,128,255,255),(1,0,255,0),(255,254,1,1)]
def oracle(name,values):
    a,b,*rest=values
    if name=='carryWord':return ((a+b)**2-(a-b)**2)//4
    if name=='forceWord':return sum(x*y for x,y in zip((a,b),rest,strict=True))
    if name=='radialWord':return a*(b**3)
    raise ValueError(name)
