# SPDX-License-Identifier: LicenseRef-NatsukiYamaguchi-Academic-NC-1.0
# Copyright (c) 2026 Natsuki Yamaguchi
edges={k:[(1,1,1),(1,0,1),(2,1,2),(255,255,1),(255,1,128),(254,1,255),(128,128,255),(1,255,254),(0,128,128)] for k in ('transferWord','radiusWord')}
edges['squareWord']=[(127,255),(128,255),(129,255),(254,255),(182,181)]
def oracle(name,values):
    a,b,*tail=values
    if name=='squareWord':return a**2*b
    if name=='transferWord':return ((a+b)**2-(a-b)**2)*tail[0]//2
    if name=='radiusWord':return sum(x*x for x in values)
    raise ValueError(name)
