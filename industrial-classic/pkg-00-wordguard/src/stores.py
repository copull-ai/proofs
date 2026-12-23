# SPDX-License-Identifier: MIT
# Copyright (c) 2026 Natsuki Yamaguchi
"""Recognize the tested x86-64 zero-store patterns with GNU objdump.

Run this separate diagnostic with --rustc rustc to add the atomic Rust entry.
An unfamiliar assembly pattern needs manual review. Counts are *static sites*.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

SRC = Path(__file__).resolve().parent


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def execute(folder, label, command):
    p = subprocess.run(command, cwd=folder, input=b"", timeout=120, capture_output=True,
                       env=dict(os.environ, LC_ALL="C", TMPDIR=str(folder)))
    (folder / (label + ".out")).write_bytes(p.stdout)
    (folder / (label + ".err")).write_bytes(p.stderr)
    require(not p.returncode and not p.stderr, label + " failed " + p.stderr[-500:].decode("utf8", "replace"))
    return p.stdout.decode("ascii")


def disassemble(folder, stem):
    assembly = execute(folder, stem, ["objdump", "-drw", "-M", "intel", stem + ".o"])
    require("elf64-x86-64" in assembly, "Expected x86-64 ELF")
    return assembly


def volatile_test(work, language, compiler, opt):
    folder = work / (language + opt)
    folder.mkdir()
    if language == "c99":
        flags = ["-std=c99"]
        filename = "check.c"
        header = '#include "wordguard.c"\nvoid local_wipe(void)'
        name = "wg_wipe"
    else:
        flags = ["-std=c++20", "-fno-rtti", "-fno-exceptions"]
        filename = "check.cpp"
        header = '#include "wordguard.hpp"\nextern "C" void local_wipe()'
        name = "wordguard::wipe"
    source = header + " {\n    uint32_t data[4];\n    " + name + "(data, 4);\n}\n"
    (folder / filename).write_text(source)
    args = ["-" + opt, *flags, "-Wall", "-Wextra", "-Werror", "-pedantic-errors",
            "-ffreestanding", "-fno-builtin", "-fno-stack-protector", "-ffunction-sections",
            "-fno-asynchronous-unwind-tables", "-mno-red-zone"]
    execute(folder, "build", [compiler, *args, "-I", SRC / language, "-c", filename, "-o", "check.o"])
    asm = disassemble(folder, "check")
    require("<local_wipe>:" in asm, "Missing local_wipe")
    body = asm.split("<local_wipe>:", 1)[1].split("\n\n")[0]
    matches = re.findall(r"\bmov\s+DWORD PTR \[rsp(?:\+0x([0-9a-f]+))?\],0x0\b", body)
    offsets = [int(value or "0", 16) for value in matches]
    require(sorted(offsets) == [0, 4, 8, 12], "Expected four direct zero stores to a local array")
    return {"flags": args, "stack_offsets_bytes": offsets, "object_sha256": digest(folder / "check.o"),
            "source_sha256": digest(folder / filename), "disassembly_sha256": digest(folder / "check.out")}


def atomic_test(work, rustc):
    folder = work / "rust"
    folder.mkdir()
    cfg = execute(folder, "cfg", [rustc, "--print", "cfg"])
    require('target_has_atomic="32"' in cfg.splitlines(), "Requires 32-bit atomics")
    args = ["--crate-type=lib", "--edition=2024", "-Dwarnings", "-Copt-level=3",
            "-Cpanic=abort", "-Ccodegen-units=1"]
    execute(folder, "library", [rustc, *args, "--crate-name=wordguard", "--emit=link,obj,llvm-ir",
                                SRC / "rust/wordguard.rs"])
    probe = """#![no_std]
#![forbid(unsafe_code)]
use core::sync::atomic::AtomicU32;
pub extern "C" fn no_read(a:u32,b:u32,x:u32,y:u32) {
    let words=[a,b,x,y].map(AtomicU32::new);
    wordguard::wipe_atomic(&words);
}
"""
    (folder / "observer.rs").write_text(probe)
    execute(folder, "caller", [rustc, *args, "--emit=obj", "--extern", "wordguard=libwordguard.rlib",
                               "observer.rs"])
    caller = disassemble(folder, "observer")
    asm = disassemble(folder, "wordguard")
    hit = re.search(r"^[0-9a-f]+ <([^>]*wipe_atomic[^>]*)>:\n(.+?)(?:\n\n|\Z)", asm, re.M | re.S)
    require(hit is not None, "Missing wipe_atomic")
    symbol, body = hit.groups()
    require(re.search(r"\bcall\b[^\n]*" + re.escape(symbol), caller), "Missing call from no_read")
    sites = re.findall(r"\bmov\s+DWORD PTR \[[^]]+\],0x0\b", body)
    ir = (folder / "wordguard.ll").read_text()
    found = re.search(r"^define [^\n]*@" + re.escape(symbol) + r"\(.*?^}", ir, re.M | re.S)
    require(found is not None, "Missing LLVM definition")
    fences = found[0].count('fence syncscope("singlethread") seq_cst')
    atomic = found[0].count("store atomic i32 0,")
    require(fences == 2 and atomic and sites, "Inspect compiler fences and zero stores manually")
    return {"flags": args, "caller_references_wipe_atomic": True, "compiler_fences_in_ir": fences,
            "atomic_store_sites_in_ir": atomic, "zero_store_sites_in_assembly": len(sites),
            "hashes": {p: digest(folder / p) for p in ("observer.rs", "observer.o", "observer.out",
                                                        "wordguard.o", "wordguard.out")}}


def verify(work, options):
    results = {}
    for language, tool in (("c99", options.cc), ("cpp20", options.cxx)):
        for opt in ("O2", "O3"):
            results[language + opt] = volatile_test(work, language, tool, opt)
    if options.rustc:
        results["rust"] = atomic_test(work, options.rustc)
    return {"status": "pass", "builds": len(results), "results": results}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, help="Keep the objects and disassembly in a new directory")
    parser.add_argument("--cc", default="gcc")
    parser.add_argument("--cxx", default="g++")
    parser.add_argument("--rustc", help="Also inspect this Rust compiler's atomic code")
    options = parser.parse_args()
    if options.out:
        work = options.out.resolve()
        work.mkdir(mode=0o700)
        result = verify(work, options)
        (work / "result.json").write_text(json.dumps(result, sort_keys=True) + "\n")
    else:
        with tempfile.TemporaryDirectory() as tmp:
            result = verify(Path(tmp), options)
    print(json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
