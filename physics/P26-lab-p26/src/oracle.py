# SPDX-License-Identifier: LicenseRef-NatsukiYamaguchi-Academic-NC-1.0
# Copyright (c) 2026 Natsuki Yamaguchi
edges={'diagonalWord':[(2,3,7),(255,255,1),(255,1,128),(254,1,255),(128,128,255),(1,255,254)],
       'bondWord':[(127,255),(128,255),(129,255),(254,255),(182,181)],
       'divisorWord':[(0,3),(2,3),(127,255),(128,255),(1,255),(255,1),(128,128),(254,255)]}
def oracle(name,values):
    a,b,*tail=values
    if name=='diagonalWord':return a*tail[0]+b*tail[0]
    if name=='bondWord':return ((a+b)**2-(a-b)**2)//4
    if name=='divisorWord':return (a+b)**2-b*b
    raise ValueError(name)
