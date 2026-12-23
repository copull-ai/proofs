# SPDX-License-Identifier: LicenseRef-NatsukiYamaguchi-Academic-NC-1.0
# Copyright (c) 2026 Natsuki Yamaguchi
edges={'nodeWord':[(255,255,255,1),(255,255,255,2),(255,255,255,3),(128,128,255,255),
    (255,1,255,255),(255,254,1,255),(85,128,255,255),(23,19,129,211),(1,255,128,254),(0,128,0,255)],
    'spanWord':[(255,1,255),(255,2,255),(255,3,255),(128,128,255),(251,243,156),(255,254,255),
    (127,1,128),(254,128,128),(129,255,255)]}
for k in ('matchWord','passiveWord'):
    edges[k]=[(1,0),(0,1),(127,127),(128,128),(254,255),(255,254),(127,128),(128,127)]
def oracle(name,values):
    if name=='nodeWord':
        l,r,x,y=values
        left=(r-l)*x+2*l*y
        right=(l-r)*y+2*r*x
        assert left+(l+r)*x==right+(l+r)*y
        return left+(l+r)*x
    if name=='spanWord':
        l,r,x=values;return l*x+r*x
    if name=='matchWord':
        a,b=values;return int((b-a)**2==0)
    if name=='passiveWord':
        d,m=values;return int(d*d-m*m>=0)
    raise ValueError(name)
