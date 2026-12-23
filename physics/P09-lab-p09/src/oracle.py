# SPDX-License-Identifier: LicenseRef-NatsukiYamaguchi-Academic-NC-1.0
# Copyright (c) 2026 Natsuki Yamaguchi
edges={
 'levelWord':[(1,4),(3,2),(7,0),(255,1)],
 'crestWord':[(1,3),(3,1),(3,3),(254,255)],
 'depthWord':[(4,1,3),(2,3,1),(4,1,7),(4,1,5),(4,1,4),(4,1,6),(0,7,1),(255,255,1)],
 'fluxWord':[(7,2),(7,0),(0,7),(255,254)],
 'sourceWord':[(4,2),(4,0),(2,4),(2,2),(254,255),(255,254)],
 'forceWord':[(4,2,2),(4,0,0),(2,2,2),(2,4,0),(255,0,255),(255,1,255)]}
def oracle(name,values):
    x,y,*other=values
    if name=='levelWord':return x+y
    if name=='crestWord':return max(x,y)
    if name=='depthWord':return max(0,x+y-max(y,other[0]))
    if name=='fluxWord':return x*y
    if name=='sourceWord':return max(0,x**2-y**2)
    if name=='forceWord':return y**2+other[0]**2+2*max(0,x**2-y**2)
    raise ValueError(name)
