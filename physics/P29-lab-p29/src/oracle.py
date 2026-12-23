# SPDX-License-Identifier: LicenseRef-NatsukiYamaguchi-Academic-NC-1.0
# Copyright (c) 2026 Natsuki Yamaguchi
edges={'pivotWord':[(2,7,3,11),(1,2,3,4),(255,255,1,1),(255,1,128,255),(254,1,255,128),(128,128,255,255),(1,255,254,1),(0,128,128,128)],
       'edgeWord':[(1,2,1),(2,7,105),(128,128,255),(129,255,128),(255,1,255)],
       'bondWord':[(2,1),(3,2),(127,255),(128,255),(129,255),(254,255),(182,181)]}
def oracle(name,values):
    x,u,*tail=values
    if name=='pivotWord':
        y,v=tail
        return (x+u)*(y+v)-u*y
    if name=='edgeWord':return x*tail[0]+u*tail[0]
    if name=='bondWord':return ((x+u)**2-(x-u)**2)//4
    raise ValueError(name)
