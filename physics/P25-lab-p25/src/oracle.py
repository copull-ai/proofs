# SPDX-License-Identifier: LicenseRef-NatsukiYamaguchi-Academic-NC-1.0
# Copyright (c) 2026 Natsuki Yamaguchi
edges={'capacityWord':[(255,1),(255,2),(255,254),(254,255),(128,128),(254,1),(127,255),(255,127)]}
for k in ('modeWord','marginWord','domainWord'):
    edges[k]=[(3,1,1,d) for d in (8,9,10)]+[(255,255,1,255),(255,254,255,255),
         (255,0,1,255),(255,1,1,0),(255,255,0,0),(0,0,255,255),(2,9,1,36),
         (254,255,255,254),(0,1,1,1),(1,0,0,1),(255,255,255,254),(4,1,1,4)]
def oracle(name,values):
    if name=='capacityWord':
        m,x=values;return x*m**2
    n,p,m,d=values
    delta=d*m**2-p*n**2
    if name=='modeWord':return int(delta<=0)+int(delta<0)
    if name=='marginWord':return abs(delta)
    if name=='domainWord':return int(n*m*d!=0 and d-p>=0)
    raise ValueError(name)
