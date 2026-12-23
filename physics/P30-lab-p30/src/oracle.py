# SPDX-License-Identifier: LicenseRef-NatsukiYamaguchi-Academic-NC-1.0
# Copyright (c) 2026 Natsuki Yamaguchi
edges={k:[(1,1,1),(1,0,1),(2,3,27),(2,3,114),(255,255,1),(255,1,128),(254,1,255),(128,128,255),(1,255,254),(0,128,128)] for k in ('resultantWord','inertiaWord')}
edges['springWord']=edges['loadWord']=[(2,1),(3,2),(127,255),(128,255),(129,255),(254,255),(182,181)]
def oracle(name,values):
    a,b,*tail=values
    if name=='springWord':return 2*a+b
    if name=='loadWord':return ((a+b)**2-(a-b)**2)//4
    if name=='resultantWord':return a*tail[0]+b*tail[0]
    if name=='inertiaWord':return (3*(a+b)**2+(a-b)**2)*tail[0]//2
    raise ValueError(name)
