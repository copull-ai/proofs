# SPDX-License-Identifier: LicenseRef-NatsukiYamaguchi-Academic-NC-1.0
# Copyright (c) 2026 Natsuki Yamaguchi
edges={
 'scaleWord':[(4,1),(4,3),(4,5),(4,7),(254,255)],
 'lowerWord':[(4,8),(20,8),(4,16),(20,16),(4,24),(20,24),(65535,65534)],
 'upperWord':[(12,8),(28,20),(12,16),(28,24),(65534,65535)],
 'slopeWord':[(4,8),(8,12),(8,8),(8,7),(65534,65535)],
 'densityWord':[(8,20),(12,20),(12,24),(16,16),(20,12),(65024,65025)],
 'velocityWord':[(8,20),(12,20),(12,24),(16,16),(65024,65025)]}
def oracle(name,values):
    a,b=values
    if name=='scaleWord':return a*b
    if name=='lowerWord':return max(a,b)
    if name=='upperWord':return min(a,b)
    if name=='slopeWord':return int(a<b)
    if name=='densityWord':return max(0,b-a)
    if name=='velocityWord':return a+b
    raise ValueError(name)
