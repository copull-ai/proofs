# SPDX-License-Identifier: MIT
# Copyright (c) 2026 Natsuki Yamaguchi
"""Recompute the recorded file hashes and repeat selected public tests."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

SRC = Path(__file__).resolve().parent
RECEIPTS = SRC.parent / "receipts"


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def read(name):
    return json.loads((RECEIPTS / name).read_bytes())


def check_files():
    files = read("identity.json")["files"]
    require(files and "src/test.py" in files and "receipts/functions.json" in files, "Incomplete file list")
    for name, expected in files.items():
        require(re.fullmatch(r"(?:src|receipts)/(?:[a-zA-Z0-9]+/)*[a-zA-Z0-9]+\.[a-zA-Z0-9]+", name),
                "Unexpected file name")
        file = SRC.parent / name
        require(file.resolve() == file and file.is_file(), "Missing or indirect file " + name)
        require(digest(file) == expected, "File differs " + name)
    # The direct selection expression and the standalone equality mask use
    # identical arithmetic. This catches changes to just one copy.
    code = (SRC / "c99/wordguard.c").read_text()
    mask = code.split("uint32_t wg_equal_mask(", 1)[1].split("{\n", 1)[1].split("\n}", 1)[0]
    pick = code.split("uint32_t wg_choose(", 1)[1].split("{\n", 1)[1].split("\n    return", 1)[0]
    require(mask.replace("return ", "const uint32_t mask = ") == pick, "Equality calculations differ")
    return len(files)


def run(work, command):
    p = subprocess.run(command, cwd=work, input=b"", timeout=360, capture_output=True,
                       env=dict(os.environ, TMPDIR=str(work)))
    require(p.returncode == 0, "Test failed\n" + p.stderr[-2000:].decode("utf8", "replace"))
    return p.stdout


def check_values(work, options):
    args = [sys.executable, "-ISB", SRC / "test.py"]
    if options.all:
        args += ["--all", "--iec-include", options.iec_include.resolve(), "--rustc", options.rustc]
    result = json.loads(run(work, args))
    expected = read("functions.json")["values"]
    suites = expected["suites"] if options.all else {"c99": expected["suites"]["c99"]}
    require(result == dict(expected, suites=suites), "Functional results differ")
    return {name: data["rows"] for name, data in result["suites"].items()}


def check_miter(work):
    for name in ("wordguard.v", "miter.v"):
        shutil.copyfile(SRC / "rtl" / name, work / name)
    results = {}
    for case in ("proof", "negative"):
        extra = "-DNEGATIVE_TEST " if case == "negative" else ""
        query = ("read_verilog " + extra + "wordguard.v miter.v; hierarchy -top miter; flatten; proc; "
                 "sat -set mismatch 1 -show a,b,x,y,clear -dump_cnf " + case + ".cnf")
        answer = run(work, ["yosys", "-Q", "-T", "-p", query])
        tag = b"no model found." if case == "proof" else b"model found:"
        require(answer.count(b"SAT solving finished - " + tag) == 1, "Miter check failed " + case)
        actual = digest(work / (case + ".cnf"))
        results[case] = {"result": "UNSAT" if case == "proof" else "SAT",
                         "same_cnf": actual == read("miter.json")[case]["input_sha256"]}
    return results


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--all", action="store_true", help="Repeat all functional suites")
    parser.add_argument("--iec-include", type=Path, help="MatIEC C header directory for --all")
    parser.add_argument("--rustc", default="rustc")
    parser.add_argument("--stores", action="store_true", help="Repeat the x86-64 store checks with Rust")
    parser.add_argument("--miter", action="store_true", help="Repeat both Yosys SAT queries")
    parser.add_argument("--rebuild", action="store_true", help="Rebuild and compare the Wasm bytes")
    parser.add_argument("--clang", default="clang")
    parser.add_argument("--linker", default="wasm-ld")
    options = parser.parse_args()
    if options.all and not options.iec_include:
        parser.error("--all requires --iec-include")
    report = {"files_verified": check_files()}
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        report["rows"] = check_values(work, options)
        if options.stores:
            got = json.loads(run(work, [sys.executable, "-ISB", SRC / "stores.py", "--rustc", options.rustc]))
            require(got["status"] == "pass" and got["builds"] == 5, "Missing store checks")
            report["store_builds"] = got["builds"]
            report["same_store_records"] = got == read("stores.json")["optimized"]
        if options.miter:
            report["miter"] = check_miter(work)
        if options.rebuild:
            dest = work / "rebuilt.wasm"
            run(work, [sys.executable, "-ISB", SRC / "wasm/build.py", "--clang", options.clang,
                       "--linker", options.linker, dest])
            require(digest(dest) == digest(SRC / "wasm/wordguard.wasm"), "Different Wasm bytes")
            report["rebuilt_wasm_sha256"] = digest(dest)
    print(json.dumps(dict(report, status="pass"), sort_keys=True))


if __name__ == "__main__":
    main()
