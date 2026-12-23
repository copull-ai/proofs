# SPDX-License-Identifier: LicenseRef-NatsukiYamaguchi-Academic-NC-1.0
# Copyright (c) 2026 Natsuki Yamaguchi
edges={k:[(1,1,1),(2,1,5),(128,255,255),(128,128,255),(255,255,254),(255,127,254),(0,128,255)] for k in ('axisWord','couplingWord')}
edges['diagonalWord']=[(2,1),(128,255),(181,255),(255,1)]
def oracle(name,values):
    a,b,*state=values
    if name=='diagonalWord':return a**2*b
    z=state[0]
    if name=='couplingWord':return ((a+b)**2-(a-b)**2)*z//2
    if name=='axisWord':return ((a+b)**2+(a-b)**2)*z//2
    raise ValueError(name)
