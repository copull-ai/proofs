# SPDX-License-Identifier: LicenseRef-NatsukiYamaguchi-Academic-NC-1.0
# Copyright (c) 2026 Natsuki Yamaguchi
edges={'branchWord':[(0,255,255),(255,0,255),(255,254,255),(255,253,255),(255,252,255),(0,0,255),
    (0,1,1),(255,254,1),(254,255,1),(128,129,255),(129,128,255)],
    'routeWord':[(0,0,255),(0,255,255),(255,255,255),(128,128,255),(128,127,255),(127,128,255),(254,254,128),(254,255,128)],
    'pointWord':[(0,0),(255,254),(255,129),(255,128),(127,255),(128,255),(254,255)]}
def oracle(name,values):
    if name=='pointWord':
        a,b=values;return ((a+b)**2-(a-b)**2)//4
    a,b,i=values
    if name=='branchWord':return i*255+a*i-b*i
    if name=='routeWord':return [i,0][int((a-b)**2>0)]
    raise ValueError(name)
