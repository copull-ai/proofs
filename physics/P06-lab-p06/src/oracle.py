# SPDX-License-Identifier: LicenseRef-NatsukiYamaguchi-Academic-NC-1.0
# Copyright (c) 2026 Natsuki Yamaguchi
edges={
 'massWord':[(1,2),(2,1),(255,254)],
 'heatWord':[(2,2),(10,1),(254,255)],
 'powerWord':[(1,2,2),(2,1,10),(255,255,254)],
 'thrustWord':[(1,2,2),(2,1,10),(255,255,254)],
 'entropyWord':[(1,2,2,10),(2,10,1,2),(1,2,2,8),(1,2,2,7),(1,2,2,9),(0,1,2,3)]}
def oracle(name,values):
    if name=='entropyWord':
        r,p,s,q=values
        return int(p*s**2<=q*r**2)
    a,v,*p=values
    if name=='massWord':return a*v
    if name=='heatWord':return a*v**2
    if name=='powerWord':return a*v**3+p[0]*v
    if name=='thrustWord':return 4*a*v**2+p[0]
    raise ValueError(name)
