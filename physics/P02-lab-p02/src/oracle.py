# SPDX-License-Identifier: LicenseRef-NatsukiYamaguchi-Academic-NC-1.0
# Copyright (c) 2026 Natsuki Yamaguchi
def oracle(name, args):
    if name=='periodWord': return sum(args)
    if name=='checkWord':
        a,p,b,q=args
        return int((a-b)==(q-p))
    if name=='helicityWord':
        x,y,z=args
        return 2*(x*y + x*z + y*z + z*z)
    raise ValueError(name)
edges={
    'periodWord': [(254,255),(255,254),(255,1),(200,56),(1,7),(4,4)],
    'checkWord': [(255,255,255,254),(255,1,0,0),(255,1,1,255),(1,5,4,2),(3,5,6,2),(7,2,4,5),(7,2,5,5),(1,2,1,3),(127,129,255,1),(0,255,255,0),(0,255,254,0)],
    'helicityWord': [(1,3,7),(4,6,4),(2,3,0),(1,6,0),(2,1,0),(2,2,0),(128,129,127),(0,0,255)]
}
