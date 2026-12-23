# SPDX-License-Identifier: LicenseRef-NatsukiYamaguchi-Academic-NC-1.0
# Copyright (c) 2026 Natsuki Yamaguchi
edges={k:[(0,255),(1,2),(127,253),(127,254),(127,255),(128,255),(255,254),(255,128)] for k in ('scaleWord','kickWord','stableWord')}
def oracle(name,values):
    a,b=values
    if name=='scaleWord':return 2*b*a**2
    if name=='kickWord':return ((a+b)**2-(a-b)**2)//4
    if name=='stableWord':return int(4*a*a-b*b>0)
    raise ValueError(name)
