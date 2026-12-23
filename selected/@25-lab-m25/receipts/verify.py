#!/usr/bin/env python3
# Copyright (c) 2026 Natsuki Yamaguchi
# Licence: the terms in spec/ of the edition that contains this file.
"""Verify one local edition. First authenticate the manifest via an independent channel."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import stat
import subprocess as sp
import sys
import tempfile

ROOT=Path(__file__).absolute().parent.parent
TABLE="receipts/SHA256SUMS"
MD="spec/sheet.json"
AREAS=frozenset(("spec","src","proof","receipts"))
VERSION="trism-sheet/1"
HEX=re.compile(r"[0-9a-f]{64}")
COMPONENT=re.compile(r"[A-Za-z0-9_][A-Za-z0-9_+.-]*")
LEVEL={"planned","finite","exhaustive","model","compiled","formal","physical","blocked"}
TIERS=("free","paid","research","private")
LANG=("ja","de","en")
REQUIRED={TABLE, MD,"verify.sh","receipts/verify.py","receipts/checks.json","src/test.py","proof/scope.json",
          "spec/manual_JA.md","spec/manual_EN.md","spec/manual_DE.md","spec/terms_DE.pdf"}
def check(ok, label):
    if not ok: raise ValueError(label)
def filehash(f):
    with f.open("rb")as s:return hashlib.file_digest(s,"sha256").hexdigest()
def decode(raw):
    def pairs(xs):
        a=dict(xs)
        check(len(a)==len(xs),"duplicate JSON key")
        return a
    def bad(_): raise ValueError("nonfinite JSON value")
    return json.loads(raw,object_pairs_hook=pairs,parse_constant=bad)
def read(root,name):
    return decode((root/name).read_text(encoding="utf-8"))
def walk(root):
    check(root.is_absolute() and root.resolve()==root and root.is_dir(),"package path")
    seen=set()
    todo=[root]
    while todo:
        d=todo.pop()
        for f in d.iterdir():
            path=f.relative_to(root)
            ident=path.as_posix()
            st=f.lstat()
            check(COMPONENT.fullmatch(f.name)and len(f.name)<=120 and len(path.parts)<=14 and len(ident)<=340
                  and not f.name.endswith(".") and ident.casefold()not in seen,"name collision or invalid name")
            seen.add(ident.casefold())
            check(not st.st_mode & 0o7000 and not stat.S_ISLNK(st.st_mode),"unsafe link or mode")
            if stat.S_ISDIR(st.st_mode):
                check(path.parts[0]in AREAS and any(f.iterdir()),"empty or unknown directory")
                todo.append(f)
            else:
                check(stat.S_ISREG(st.st_mode)and st.st_nlink==1 and st.st_size>0 and
                      (path.parts[0] in AREAS and len(path.parts)>1 or ident=="verify.sh"),"unmanaged entry")
                yield ident
def inventory(root):
    return {f:filehash(root/f)for f in sorted(walk(root))if f!=TABLE}
def records(index):
    return "".join(val+"  "+k+"\n"for k,val in sorted(index.items())).encode("ascii")
def check_strings(d):
    check(type(d)is dict and set(d)==set(LANG) and all(type(v)is str and v.strip()for v in d.values()),"missing translation")
def originals(root,index,sheet,proof):
    key="receipts/originals.json"
    rec=read(root,key)
    check(proof.get("originals")==index[key] and proof.get("independent_review") is False
          and sheet["tier"]=="research" and sheet["status"]=="tested","historical scope")
    check(rec["schema"]=="trism-originals/1" and sheet["id"]=="lab-m%02d"%rec["number"]
          and 0<rec["number"]<=30 and rec["lean"]==proof["lean"]=="4.36.0" and rec["imports"]==0
          and rec["gate_rerun"]is False and rec["axioms"]==proof["axioms"]==[]
          and HEX.fullmatch(rec["readback"])and HEX.fullmatch(rec["source_table"]),"readback identity")
    images=rec["images"]
    check(isinstance(images,list) and len(images)==proof["original_count"] and 1<=len(images)<=2
          and len({line["source"]for line in images})==len(images),"source count")
    files={line["name"]for line in images}
    check(files=={p for p in index if p.lower().endswith(".lean")}and len(files)==len(images),"archive membership")
    gate=rec["signal"]
    for row in images:
        name=row["name"]
        check(name=="proof/"+row["tag"]+".lean" and rec["number"]in row["slots"]and HEX.fullmatch(row["receipt"])
              and row["source"]==index[name]==proof["subjects"][name],"archival hash")
        check(set(row["entries"])=={"active","priority"}and all(HEX.fullmatch(t["image"])and t["depending"]==0
             and t["constants"]==row["constants"]>0 and 0<t["theorems"]<=t["constants"]
             for t in row["entries"].values()),"declaration audit")
        code=(root/name).read_text(encoding="utf-8")
        check(not re.search(r"(?m)^\s*import\b",code),"unexpected import")
        if row is images[0]:
            src=code.splitlines()
            check(gate["tag"]==row["tag"] and 1<=gate["line"]<=len(src)
                  and gate["theorem"]in[t.split(".")[-1]for t in row["roots"]]
                  and re.match(r"^theorem +"+re.escape(gate["theorem"])+r"\b",src[gate["line"]-1]),"source line")
    check(sum(v["constants"]for v in images)==proof["all_constants"]==rec["all_constants"],"readback sum")

def declared(root,index):
    sheet=read(root,MD)
    proof=read(root,"proof/scope.json")
    tests=read(root,"receipts/checks.json")
    check(set(sheet)=={"schema","id","revision","tier","scope","status","license","editions","name","summary",
                      "domain","contract","limits","claims","units"} and sheet["schema"]==VERSION,"datasheet layout")
    check(re.fullmatch(r"[a-z0-9][a-z0-9-]{1,61}",sheet["id"])and re.fullmatch(r"[0-9]+\.[0-9]+\.[0-9]+",sheet["revision"]),"identity")
    check(sheet["tier"]in TIERS and sheet["status"]in ("draft","tested","reviewed","sealed")
          and sheet["scope"]=="local-only","reserved scope")
    for k in ("name","summary","contract","limits"):
        check_strings(sheet[k])
    for key in ("domain","units"):
        check(type(sheet[key])is str and 0<len(sheet[key])<400,"units or domain")
    draft="spec/license.json" not in index or read(root,"spec/license.json")["release"]=="draft"
    check(sheet["license"]=={"document":index["spec/terms_DE.pdf"],"draft":draft,"patent_grant":False},"terms reference")
    edition=sheet["editions"]
    check(type(edition)is dict and len(edition)>0,"no editions")
    for tag,names in edition.items():
        check(COMPONENT.fullmatch(tag)and isinstance(names,list)and names and len(names)==len(set(names))
              and all(v.startswith("src/") and v in index for v in names),"missing edition input")
    check(proof["version"]=="1"and type(proof["assertions"])is list and proof["assertions"]
          and proof["limits"] and proof["level"] in LEVEL|{"archival"},"proof scope")
    check(type(proof["subjects"])is dict and all(s in index and index[s]==h for s,h in proof["subjects"].items()),"proof target")
    check(proof["subjects"],"missing proof target")
    if proof["level"]=="archival":originals(root,index,sheet,proof)
    if proof["level"]=="formal":
        check(proof["lean"]=="4.36.0"and proof["axioms"]==[] and proof["all_constants"]>0
              and HEX.fullmatch(proof["source_sha256"])and HEX.fullmatch(proof["gate_sha256"]),"proof identity")
    if sheet["status"]=="sealed":
        check(proof["level"]=="formal"and proof["independent_review"] is True,"review gate")
    check(tests["schema"]=="trism-checks/1"and sheet["id"]==tests["id"] and
          type(tests["observations"])is list and tests["observations"],"observations")
    ids=set()
    for r in tests["observations"]:
        key=r["id"]
        check(COMPONENT.fullmatch(key) and key not in ids and r["kind"]in LEVEL and
              type(r["cases"])is int and r["cases"]>=0 and type(r["scope"])is str and r["scope"].strip(),"observation")
        ids.add(key)
        check(r["basis"] and all(n in index and index[n]==h for n,h in r["basis"].items()),"evidence changed")
        if r["kind"]in {"planned","blocked"}:
            check(r["cases"]==0 and r["accepted"]is False,"unmeasured assertion")
        else:
            check(r["cases"]>0 and r["accepted"]is True,"missing evidence")
    check(isinstance(sheet["claims"],list)and len(set(sheet["claims"]))==len(sheet["claims"]) and
          set(sheet["claims"])==ids,"sheet and measurements differ")
    return sheet
def verify(root,wanted=None):
    idx=inventory(root)
    check(REQUIRED-{TABLE}<=set(idx)and (root/TABLE).is_file(),"incomplete")
    raw=records(idx)
    check(raw==(root/TABLE).read_bytes(),"file set or contents differ")
    sig=hashlib.sha256(raw).hexdigest()
    if wanted is not None:check(sig==wanted and HEX.fullmatch(wanted),"untrusted manifest")
    sheet=declared(root,idx)
    return dict(package=sheet["id"],status=sheet["status"],manifest=sig,files=len(idx),pinned=wanted is not None)
def main():
    parser=argparse.ArgumentParser(allow_abbrev=False)
    parser.add_argument("--manifest",help="SHA-256 supplied separately by the reviewer")
    parser.add_argument("--inventory",action="store_true",help="verify the envelope without executing the sample")
    opt=parser.parse_args()
    os.umask(0o077)
    result=verify(ROOT,opt.manifest)
    tested=not opt.inventory
    if tested:
        with tempfile.TemporaryDirectory(prefix="local-product-")as work:
            folder=Path(work)
            check(not folder.is_relative_to(ROOT),"use a separate temporary directory")
            env={"PATH":"/usr/bin:/bin","TMPDIR":work,"HOME":work,"LC_ALL":"C.UTF-8","TZ":"UTC",
                 "PYTHONDONTWRITEBYTECODE":"1","SOURCE_DATE_EPOCH":"1700000000"}
            p=sp.run([sys.executable,"-ISB",ROOT/"src/test.py"],stdin=sp.DEVNULL,timeout=420,
                    env=env,cwd=folder,stdout=sp.PIPE,stderr=sp.PIPE)
            check(p.returncode==0 and not p.stderr and p.stdout.strip(),"execution failed")
            check(result==verify(ROOT,opt.manifest),"sample changed")
            result["result_sha256"]=hashlib.sha256(p.stdout).hexdigest()
            print(p.stdout.decode("utf-8").strip())
    result["example_ran"]=tested
    print(json.dumps(result,ensure_ascii=True,sort_keys=True))
if __name__=="__main__":
    try:main()
    except (ValueError,TypeError,KeyError,OSError,OverflowError,RecursionError,sp.SubprocessError)as exc:
        print("STOP",type(exc).__name__,file=sys.stderr)
        sys.exit(2)
