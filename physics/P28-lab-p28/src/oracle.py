# SPDX-License-Identifier: LicenseRef-NatsukiYamaguchi-Academic-NC-1.0
# Copyright (c) 2026 Natsuki Yamaguchi
edges={k:[(1,1,1),(1,0,1),(2,1,2),(2,3,4),(255,255,1),(255,1,128),(254,1,255),(128,128,255),(1,255,254),(0,128,128)] for k in ('decayWord','scaleWord')}
edges['armWord']=[(2,1),(3,2),(127,255),(128,255),(129,255),(254,255),(182,181)]
def oracle(name,values):
    a,b,*tail=values
    if name=='armWord':return a**2*b
    if name=='decayWord':return ((a+b)**2-(a-b)**2)*tail[0]//2
    if name=='scaleWord':return ((a+b)**2+(a-b)**2)*tail[0]//2
    raise ValueError(name)
