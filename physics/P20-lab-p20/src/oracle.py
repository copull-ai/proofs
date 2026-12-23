# SPDX-License-Identifier: LicenseRef-NatsukiYamaguchi-Academic-NC-1.0
# Copyright (c) 2026 Natsuki Yamaguchi
edges={'spinWord':[(35,24),(35,54),(35,36),(128,255),(254,128),(254,255)],
       'sourceWord':[(4608,24,25),(4608,25,25),(4608,24,24),(32768,255,255),(65535,254,255),(32767,254,255)],
       'speedWord':[(672,),(255,),(256,),(32767,),(32768,),(65534,)]}
def oracle(name,values):
    x,*rest=values
    if name=='spinWord':return (x*rest[0])**2
    if name=='speedWord':return x**2
    if name=='sourceWord':return x*((rest[0]+rest[1])**2-(rest[0]-rest[1])**2)//4
    raise ValueError(name)
