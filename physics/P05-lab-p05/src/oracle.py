# SPDX-License-Identifier: LicenseRef-NatsukiYamaguchi-Academic-NC-1.0
# Copyright (c) 2026 Natsuki Yamaguchi
def oracle(name, args):
    if name=='headWord':
        p,v=args
        return 2*p+v**2
    if name=='fluxWord':
        a,v=args
        return a*v
    if name=='crestWord': return max(args)
    raise ValueError(name)
edges={
    'headWord':[(8,2),(2,4),(8,4),(3,2),(65535,0),(65535,1),(65535,255),(32768,255),(32767,254),(0,255)],
    'fluxWord':[(2,2),(1,4),(0,255),(255,0),(255,254),(254,255),(127,128)],
    'crestWord':[(0,6),(6,0),(0,2),(2,0),(0,255),(255,0),(128,127),(127,128),(71,71)]
}
