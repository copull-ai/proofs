# SPDX-License-Identifier: LicenseRef-NatsukiYamaguchi-Academic-NC-1.0
# Copyright (c) 2026 Natsuki Yamaguchi
edges={k:[(1,2,1),(2,1,5),(128,255,255),(128,128,255),(255,255,254),(255,127,254),(0,128,255)] for k in ('mixedWord','weightWord')}
edges['blendWord']=[(2,1,4,1),(255,1,255,254),(128,255,127,255),(255,255,255,254)]
def oracle(name,values):
    a,b,x,*rest=values
    if name=='blendWord':return a**2*x+b*rest[0]
    if name=='mixedWord':return ((a+b)**2-(a-b)**2)*x//4
    if name=='weightWord':return ((a+b)**2+(a-b)**2)*x//2
    raise ValueError(name)
