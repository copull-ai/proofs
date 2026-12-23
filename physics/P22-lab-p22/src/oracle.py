# SPDX-License-Identifier: LicenseRef-NatsukiYamaguchi-Academic-NC-1.0
# Copyright (c) 2026 Natsuki Yamaguchi
edges={'minorWord':[(255,255,255,1),(255,255,255,2),(255,255,255,3),(128,128,255,255),
    (255,1,255,255),(255,254,1,255),(85,128,255,255),(23,19,129,211),(1,255,128,254),(0,128,0,255)],
    'axialWord':[(255,255),(255,128),(254,128),(255,129),(15,17),(17,16),(255,3),(137,233)]}
def oracle(name,values):
    def product(a,b):return ((a+b)**2-(a-b)**2)//4
    if name=='minorWord':
        a,b,x,y=values
        return product(a,x)+product(b,y)
    if name=='axialWord':
        return product(*values)
    raise ValueError(name)
