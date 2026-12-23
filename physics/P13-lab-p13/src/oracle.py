# SPDX-License-Identifier: LicenseRef-NatsukiYamaguchi-Academic-NC-1.0
# Copyright (c) 2026 Natsuki Yamaguchi
edges={'heatWord':[(2,3),(255,254),(254,1)],
       'pairWord':[(3,2),(255,254),(254,255)],
       'scaleWord':[(3,2,2),(3,2,3),(2,3,2),(254,255,255)],
       'checkWord':[(3,2,2,3),(3,2,1,3),(3,2,3,3),(2,0,3,0),(2,0,0,3),(255,254,254,255),(254,255,255,254),(1,0,0,0)]}
def oracle(name,values):
    if name=='heatWord':return sum(values)
    if name=='pairWord':return values[0]*values[1]
    if name=='scaleWord':
        a,b,t=values
        return t*(a+b)
    if name=='checkWord':
        c,d,x,y=values
        return int((c+d)*y-c*(x+y)>=0)
    raise ValueError(name)
