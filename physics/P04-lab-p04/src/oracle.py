# SPDX-License-Identifier: LicenseRef-NatsukiYamaguchi-Academic-NC-1.0
# Copyright (c) 2026 Natsuki Yamaguchi
def oracle(name, args):
    if name=='maximumWord': return max(args)
    if name=='growthWord':
        w,h,r=args
        return (r+1)*w+h*w**2
    if name=='observeWord':
        old,w,h=args
        return max(old,w*h)
    if name=='safeWord':
        old,r=args
        return int(old<=r+1)
    raise ValueError(name)
edges={
    'maximumWord':[(255,254),(254,255),(254,254),(12,11),(0,128)],
    'growthWord':[(12,3,35),(12,3,34),(12,3,36),(255,255,65024),(255,255,65023),(255,255,65025),(255,255,0),(255,0,65535),(1,255,254),(0,255,0)],
    'observeWord':[(0,12,3),(36,12,3),(37,12,3),(65024,255,255),(65025,255,255),(65026,255,255),(65535,0,0),(0,255,255)],
    'safeWord':[(36,35),(36,34),(36,36),(65025,65023),(65025,65024),(65535,65533),(65535,65534),(65535,65535),(1,0),(2,0),(255,254),(255,253)]
}
