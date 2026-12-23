# SPDX-License-Identifier: LicenseRef-NatsukiYamaguchi-Academic-NC-1.0
# Copyright (c) 2026 Natsuki Yamaguchi
tests=[(9,2,3),(8,1,2),(7,1,2),(4,2,2),(4,2,3),(4,2,1),(3,2,0),(255,127,127),(255,128,127),(255,255,255),(255,0,1)]
edges={'orderWord':tests,'modeWord':tests,'sumWord':[(9,2,3,0,0,1),(3,2,2,0,1,0),(4,2,2,255,0,255),(255,127,127,255,255,255),(255,255,254,255,255,255)]}
def oracle(name,values):
    q,d,v,*rest=values
    if name=='orderWord':return int(min(q-2*d,d-v,d+v)>=0)
    if name=='modeWord':
        def power(p,t):
            return (q*(p+t)-4*d*p)**2+16*v*v*p*t <= (q*(p+t))**2
        return int(power(1,0) and power(1,d*q+1))
    if name=='sumWord':
        x,y,z=rest
        signed=q*y+d*(x-2*y+z)+v*(x-z)
        return signed+2*d*y+v*z
    raise ValueError(name)
