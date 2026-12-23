# SPDX-License-Identifier: LicenseRef-NatsukiYamaguchi-Academic-NC-1.0
# Copyright (c) 2026 Natsuki Yamaguchi
examples=[(4,2,1),(4,2,3),(4,1,0),(4,1,2),(127,255,127),(128,255,127),(128,255,128),
   (255,1,1),(0,1,1),(1,255,2),(255,255,254),(0,255,255),(254,255,255)]
edges={side+k:examples for side in ['left','right'] for k in ['Mass','Momentum','Energy']}
def oracle(name,values):
    a,r,v=values
    west=name.startswith('left')
    index={'Mass':0,'Momentum':1,'Energy':2}[name[4 if west else 5:]]
    return ((a-v if west else a+v)&255)*r*v**index
