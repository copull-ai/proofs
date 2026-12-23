# SPDX-License-Identifier: LicenseRef-NatsukiYamaguchi-Academic-NC-1.0
# Copyright (c) 2026 Natsuki Yamaguchi
edges={'debitWord':[(2,),(254,)],'creditWord':[(2,),(254,)],'pairWord':[(2,3),(255,254)],
       'massWord':[(2,2,0,0),(0,0,4,4),(1,1,1,1),(255,254,253,252)],
       'gateWord':[(2,2,0,0),(1,1,0,2),(4,4,0,0),(3,3,1,1),(2,2,0,1),(3,3,1,2),(255,255,255,0),(255,255,254,0),(255,255,253,253),(255,255,254,253),(254,255,255,255)]}
def oracle(name,values):
    if name=='debitWord':return max(0,values[0]-1)
    if name=='creditWord':return min(255,values[0]+1)
    if name=='pairWord':return values[0]*values[1]
    if name=='massWord':return sum(values)
    if name=='gateWord':
        a,b,c,d=values
        after=(a-1,b-1,c+1,d+1)
        allowed=0<=min(after) and max(after)<=255 and after[0]*after[1]>=after[2]*after[3]
        if allowed:
            def measure(pop):
                v=1
                for n in pop:v*=n**n
                return v
            assert measure(after)<=measure(values)
            assert sum(after)==sum(values) and a-b==after[0]-after[1] and c-d==after[2]-after[3]
        return int(allowed)
    raise ValueError(name)
