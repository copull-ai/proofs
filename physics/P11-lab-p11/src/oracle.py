# SPDX-License-Identifier: LicenseRef-NatsukiYamaguchi-Academic-NC-1.0
# Copyright (c) 2026 Natsuki Yamaguchi
edges={'cellWord':[(1,2,0,2,0),(1,2,1,1,1),(255,255,255,254,255),(2,0,1,0,2),(255,1,255,255,0),(0,255,0,255,0)],
       'massWord':[(1,2),(2,0),(0,1),(255,254)],
       'guardWord':[(4,2),(3,2),(5,2),(509,255),(510,255),(511,255),(256,128),(255,128),(0,1)]}
def oracle(name,values):
    if name=='guardWord':
        q,k=values
        return int(q-2*k>=0)
    k,c,*state=values
    if name=='massWord':return 2*k+c
    if name=='cellWord':
        l,x,r=state
        return (2*k+c)*x+k*((l-x)+(r-x))
    raise ValueError(name)
