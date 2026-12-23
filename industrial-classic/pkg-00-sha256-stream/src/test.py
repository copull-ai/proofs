# SPDX-License-Identifier: MIT
# Copyright (c) 2026 Natsuki Yamaguchi
"""Check streaming and padding in a fresh directory, without network access."""
import argparse
import hashlib
import os
from pathlib import Path
import random
import shutil
import struct
import subprocess as sp
import tempfile

SRC=Path(__file__).resolve().parent
SUITES=("c99","cpp20","rust","rtl","plc","wasm")

def sha(data):
    return hashlib.sha256(data).hexdigest()

def corpus():
    known=[
      (b'','e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855'),
      (b'abc','ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad'),
      (b'abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq','248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1'),
      (b'abcdefghbcdefghicdefghijdefghijkefghijklfghijklmghijklmnhijklmnoijklmnopjklmnopqklmnopqrlmnopqrsmnopqrstnopqrstu','cf5b16a778af8380036ce59e7b0492370b249b11e8f07a51afac45037afee9d1'),
      (b'a'*1000000,'cdc76e5c9914fb9281a1c7e284d73e67f1809a48a497200e046d39ccc7112cd0')]
    for b,h in known:assert sha(b)==h
    rng=random.Random(938579)
    rows=[]
    def add(b,counts):
        assert counts and sum(counts)==len(b) and all(0<=n<=65536 for n in counts)
        rows.append((b,tuple(counts)))
    def pieces(n,cap):
        return [cap]*(n//cap)+[n%cap]
    for b,h in known:
        add(b,pieces(len(b),65536))
        add(b,pieces(len(b),63))
    for n in range(140):
        b=bytes((97+i)&255 for i in range(n))
        add(b,[n]);add(b,[0,*([1]*n),0])
        if n in (0,1,3,7,55,56,63,64,65,112,119,120,127,128,129):
            for cut in range(n+1):add(b,[cut,0,n-cut])
    for n in (255,256,257,511,512,513,1023,1024,1025,4096,65535,65536,65537,131072):
        b=bytes(i&255 for i in range(n))
        for cap in (55,64,255,65536):add(b,pieces(n,cap))
    for i in range(256):
        n=rng.randrange(0,4097)
        b=rng.randbytes(n)
        counts=[0]
        left=n
        while left:
            part=rng.randrange(1,min(511,left)+1)
            counts.append(part)
            left-=part
        add(b,counts)
    rows=list(dict.fromkeys(rows))
    raw=struct.pack('<I',len(rows))+b''.join(struct.pack('<II',len(msg),len(lengths))+msg+struct.pack('<'+'I'*len(lengths),*lengths) for msg,lengths in rows)
    out=b''.join(hashlib.sha256(msg).digest() for msg,_ in rows)
    assert len(rows)==1661 and len(set(b for b,_ in rows))==413
    assert sum(len(lengths) for _,lengths in rows)==45515
    return raw,out,len(rows)

def fixture():
    # One transfer whenever ready. Count from the first enabled scan after reset.
    traces=[]
    for n in [*range(196),511,4096]:
        data=bytes((17+73*i)&255 for i in range(n))
        traces.append(f"{n} {130*((n+72)//64)-7} {sha(data)}")
    return ("\n".join(traces)+"\n").encode()


def evaluate(edition,path,matiec,sanitize):
    def execute(*args,inputs=b""):
        return sp.run(args,cwd=path,input=inputs,stdout=sp.PIPE,check=True,timeout=140).stdout
    def compiler(cmd,*args):
        extra=["-fsanitize=address,undefined","-fno-sanitize-recover=all","-no-pie"] if sanitize else []
        execute(cmd,"-O2","-Wall","-Wextra","-Werror",*extra,*args,"-o","match")
    def checked(data,expect,count):
        if data!=expect:
            raise ValueError(f"{edition} digest mismatch")
        print(f"    {edition.upper():<12} {count:>6,}  PASS  {sha(data)[:16]}")
    if edition=="plc":
        if not matiec:
            raise ValueError("specify --matiec-headers with the directory containing iec_std_lib.h")
        shutil.copyfile(SRC/"plc/sha256.st",path/"sha256.st")
        execute("iec2c","sha256.st")
        compiler("gcc","-std=gnu99","-Wno-unused-parameter","-Wno-unused-function",
                 "-isystem",Path(matiec).resolve(strict=True),"-I.",SRC/"check/cycles_st.c","-lm")
        checked(execute("./match"),fixture(),198)
    elif edition=="rtl":
        execute("iverilog","-g2012","-Wall","-s","cycles","-o","check.vvp",
                SRC/"rtl/sha256.v",SRC/"check/cycles.v")
        lines=execute("vvp","check.vvp").splitlines()
        checked(b"".join(row+b"\n" for row in lines if b"$finish" not in row),fixture(),198)
    else:
        raw,answer,count=corpus()
        if edition=="wasm":
            shutil.copyfile(SRC/"wasm/sha256.wasm",path/"sha256.wasm")
            checked(execute("node",SRC/"check/host.mjs",inputs=raw),answer,count)
            return
        if edition=="c99":
            compiler("gcc","-std=c99","-Wconversion","-Wpedantic","-I",SRC/"c99",
                     SRC/"c99/sha256.c",SRC/"check/host.c")
        elif edition=="cpp20":
            compiler("g++","-x","c++","-std=c++20","-Wconversion","-Wpedantic",
                     "-I",SRC/"cpp20",SRC/"check/host.c")
        elif edition=="rust":
            flags=["--edition=2021","-Dwarnings","-Copt-level=2","-Coverflow-checks=yes"]
            execute("rustc",*flags,"--crate-type=rlib",SRC/"rust/sha256.rs","-o","libsha256.rlib")
            execute("rustc",*flags,SRC/"check/host.rs","--extern","sha256=libsha256.rlib","-o","match")
        checked(execute("./match",inputs=raw),answer,count)


def check_flash():
    """Only placement and the two reads may differ from the portable implementation."""
    guard,sep,body=(SRC/"avr8/sha256.c").read_text().partition('#include "sha256.h"')
    assert sep and "#if !defined(__AVR_ATmega328P__)" in guard and "#error " in guard
    table=sep+body
    for old,new,count in [
        ("#include <avr/pgmspace.h>\n","",1),(" PROGMEM =", " =",2),
        ("pgm_read_dword(&round_word[j])","round_word[j]",1),("pgm_read_dword(&initial[i])","initial[i]",1)
    ]:
        assert table.count(old)==count
        table=table.replace(old,new)
    portable=(SRC/"c99/sha256.c").read_text()
    notice="".join(portable.splitlines(True)[:2])
    assert guard.startswith(notice) and notice+table==portable


def main():
    if not __debug__:
        raise SystemExit("use ordinary Python without -O")
    args=argparse.ArgumentParser(allow_abbrev=False)
    args.add_argument("--suite",choices=(*SUITES,"all"),default="c99")
    args.add_argument("--sanitize",action="store_true",help="enable ASan and UBSan for the C and C++ builds")
    args.add_argument("--matiec-headers")
    opt=args.parse_args()
    os.umask(0o077)
    check_flash()
    print("    EDITION       CASES  CHECK  SHA-256 / PREFIX")
    for edition in SUITES if opt.suite=="all" else (opt.suite,):
        with tempfile.TemporaryDirectory() as work:
            evaluate(edition,Path(work),opt.matiec_headers,opt.sanitize)


if __name__=="__main__":
    main()
