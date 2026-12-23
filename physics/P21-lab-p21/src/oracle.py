# SPDX-License-Identifier: LicenseRef-NatsukiYamaguchi-Academic-NC-1.0
# Copyright (c) 2026 Natsuki Yamaguchi
edges={'ampWord':[(255,255,255,1),(255,255,255,2),(255,255,1,255),(128,128,255,255),
    (255,1,255,255),(255,254,1,255),(85,128,255,255),(23,19,129,211),(1,255,128,254),(0,128,0,255)],
    'curlWord':[(255,255,1),(255,255,2),(255,255,3),(128,255,255),(251,243,156),(255,254,255),
    (127,1,128),(254,128,128),(129,255,255)]}
def oracle(name,values):
    if name=='ampWord':
        return sum(a*b for a,b in zip(values[:2],values[2:],strict=True))
    if name=='curlWord':
        h,a,b=values
        return h*a+h*b
    raise ValueError(name)
