# SPDX-License-Identifier: LicenseRef-NatsukiYamaguchi-Academic-NC-1.0
# Copyright (c) 2026 Natsuki Yamaguchi
edges={
 'guardWord':[(1,4,3),(1,4,4),(1,4,5),(255,4,5),(1,254,255),(0,255,1)],
 'centerWord':[(4,3,2,7),(4,4,2,7),(4,5,2,7),(4,5,0,1),(255,0,255,1),(0,255,1,255)],
 'sumWord':[(2,3,9),(0,4,9),(7,5,9),(1,5,1),(65025,255,255),(65535,255,254)]}
def oracle(name,values):
    if name=='guardWord':
        a,q,k=values
        return a*int(q>=k)
    if name=='centerWord':
        q,k,x,y=values
        return max(q-k,0)*x+max(k-q,0)*y
    if name=='sumWord':
        c,k,z=values
        return c+k*z
    raise ValueError(name)
