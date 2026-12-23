# SPDX-License-Identifier: LicenseRef-NatsukiYamaguchi-Academic-NC-1.0
# Copyright (c) 2026 Natsuki Yamaguchi
"""Replay a finite experiment with a host C99 compiler and an independent Python integer oracle."""
from pathlib import Path
import ctypes as C
import sys
import hashlib
import itertools
import json
import runpy
import subprocess as sp
import tempfile

ROOT=Path(__file__).absolute().parent
def check(ok, error):
    if not ok: raise ValueError(error)
def vectors(widths,extra,per_port=1024):
    mask=[2**w-1 for w in widths]
    special=lambda m: sorted({0,1,2,m>>1,(m>>1)+1,m-1,m})
    pool=[special(m) for m in mask]
    # One boundary at a time and all corners. Keep the public experiment small.
    for i,options in enumerate(pool):
        for x,m in itertools.product(options, [0,1,2]):
            row=[p if m==2 else m for p in mask]
            row[i]=x
            yield row
    if len(mask)<=9:
        yield from itertools.product(*[[0,m] for m in mask])
    yield from extra
    for i in range(per_port):
        yield [int.from_bytes(hashlib.sha256(bytes([j])+i.to_bytes(4,"big")).digest()[-8:],"big") & m for j,m in enumerate(mask)]
def replay(root):
    api=json.loads((root/"api.json").read_bytes())
    independent=runpy.run_path(str(root/"oracle.py"))
    types={8:C.c_uint8,16:C.c_uint16,32:C.c_uint32,64:C.c_uint64}
    flags=["cc","-Wall","-Wextra","-Werror","-fPIC","-std=c99","-shared","-O2"]
    with tempfile.TemporaryDirectory() as work:
        lib=Path(work)/"local.so"
        sp.run([*flags,root/"kernels.c","-o",lib],stdin=sp.DEVNULL,check=True)
        elf=C.CDLL(str(lib))
        counts={}
        dig=hashlib.sha256()
        for name,decl in sorted(api.items()):
            kernel=getattr(elf,decl["entry"])
            kernel.argtypes=[types[n] for n in decl["inputs"]]
            kernel.restype=types[decl["result"]]
            seen=set()
            for row in vectors(decl["inputs"],decl["examples"]):
                key=tuple(row)
                if key in seen:continue
                seen.add(key)
                check(len(key)==len(decl["inputs"])and all(type(a)==int and 0<=a<2**n for a,n in zip(key,decl["inputs"])),"domain")
                got=int(kernel(*key))
                oracle=independent["oracle"](name,key)
                check(got==oracle,"unexpected value")
                dig.update((name+str(key)+"="+str(got)+"\n").encode())
            counts[name]=len(seen)
        check(len(counts)==len(api)>0,"no measurements")
        return {"counts":counts,"experiment_sha256":dig.hexdigest(),"host":"C99"}
if __name__=="__main__":
    result=replay(ROOT)
    check(result==json.loads((ROOT.parent/"receipts/experiment.json").read_bytes()),"unexpected record")
    print(json.dumps(result,sort_keys=True))
