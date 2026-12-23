# SPDX-License-Identifier: MIT
# Copyright (c) 2026 Natsuki Yamaguchi
"""Run the C99 checks by default. Select individual toolchains with --suite."""
import argparse
import hashlib
import itertools
import json
import os
from pathlib import Path
import subprocess
import tempfile

SRC = Path(__file__).resolve().parent
LIMIT = (1 << 32) - 1
CHOICES = ("c99", "cpp20", "rust", "wasm", "rtl", "plc")


def vectors():
    points = (0, 1, 65535, 65536, 2147483647, 2147483648, LIMIT)
    yield from itertools.product(points, repeat=4)
    for bit in range(32):
        yield (0, 1 << bit, LIMIT, 0)
        yield (LIMIT, LIMIT ^ (1 << bit), 0, LIMIT)
    state = 17
    for i in range(4096):
        words = []
        for _ in range(4):
            state = (1664525 * state + 1013904223) & LIMIT
            words.append(state)
        a, b, x, y = words
        yield a, a if i % 4 == 0 else b, x, x if i % 8 == 1 else y


def oracle(row):
    a, b, x, y = row
    if a == b:
        return LIMIT, x, 0
    return 0, y, 0


def text(rows):
    return "".join(" ".join(f"{v:08x}" for v in row) + "\n" for row in rows).encode("ascii")


def sha(data):
    return hashlib.sha256(data).hexdigest()


def run(work, phase, command, stdin=b""):
    result = subprocess.run(command, cwd=work, input=stdin, capture_output=True,
                            timeout=120, env=dict(os.environ, TMPDIR=str(work)))
    (work / (phase + ".out")).write_bytes(result.stdout)
    (work / (phase + ".err")).write_bytes(result.stderr)
    if result.returncode:
        reason = (result.stderr or result.stdout)[-2000:].decode("utf-8", "replace")
        raise RuntimeError(f"{phase} exited with {result.returncode}\n{reason}")
    return result.stdout


def exercise(work, suite, data, expected, options):
    target = work / suite
    target.mkdir()
    program = target / "check"
    command = [program]
    if suite in ("c99", "cpp20"):
        opt = ["-O2"]
        if options.sanitize:
            opt = ["-O1", "-fno-omit-frame-pointer", "-fsanitize=address,undefined",
                   "-fno-sanitize-recover=all", "-no-pie"]
        common = [*opt, "-Wall", "-Wextra", "-Werror", "-pedantic-errors"]
        if suite == "c99":
            build = [options.cc, "-std=c99", *common, SRC / "c99/wordguard.c", SRC / "check.c"]
        else:
            build = [options.cxx, "-std=c++20", *common, "-fno-exceptions", "-fno-rtti",
                     "-x", "c++", SRC / "check.c"]
        run(target, "compile", [*build, "-o", program])
    elif suite == "rust":
        cfg = run(target, "cfg", [options.rustc, "--print", "cfg"])
        lib = target / "libwordguard.rlib"
        args = [options.rustc, "--edition=2024", "-Dwarnings", "-O"]
        run(target, "library", [*args, "--crate-name=wordguard", "--crate-type=rlib",
                                SRC / "rust/wordguard.rs", "-o", lib])
        run(target, "compile", [*args, "--extern", f"wordguard={lib}", SRC / "rust/check.rs",
                                "-o", program])
    elif suite == "wasm":
        command = [options.node, SRC / "wasm/check.mjs"]
    elif suite == "rtl":
        (target / "vectors.txt").write_bytes(data)
        run(target, "compile", ["iverilog", "-g2012", "-s", "check", "-o", program,
                                SRC / "rtl/wordguard.v", SRC / "rtl/check.v"])
        command = ["vvp", program]
    elif suite == "plc":
        run(target, "translate", ["iec2c", "-T", target, SRC / "plc/wordguard.st"])
        run(target, "compile", [options.cc, "-std=gnu99", "-O2", "-Werror",
                                "-I", options.iec_include, "-I", target,
                                SRC / "plc/check.c", "-lm", "-o", program])
    else:
        raise ValueError("Unknown suite")
    actual = run(target, "run", command, b"" if suite == "rtl" else data)
    if actual != expected:
        first = next(i for i, pair in enumerate(
            itertools.zip_longest(actual.splitlines(True), expected.splitlines(True)), 1)
            if pair[0] != pair[1])
        raise ValueError(f"{suite} differs at row {first}")
    result = {"status": "pass", "rows": data.count(b"\n"), "output_sha256": sha(actual)}
    if suite in ("c99", "cpp20", "rust", "wasm"):
        result.update(scan_checks=10 * result["rows"], wipe_ranges=5 * result["rows"])
    if suite == "rust" and b'target_has_atomic="32"' in cfg.splitlines():
        result.update(atomic_wipe_ranges=5 * result["rows"])
    if suite in ("rtl", "plc"):
        result.update(clear_checks=2 * result["rows"])
    return result


def verify(work, options):
    cases = list(vectors())
    data = text(cases)
    expected = text(map(oracle, cases))
    (work / "inputs.txt").write_bytes(data)
    (work / "expected.txt").write_bytes(expected)
    results = {s: exercise(work, s, data, expected, options) for s in options.suite}
    return {"status": "pass", "cases_per_suite": len(cases), "inputs_sha256": sha(data),
            "sanitized": [s for s in options.suite if options.sanitize and s in ("c99", "cpp20")],
            "suites": results}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--suite", nargs="+", choices=CHOICES)
    group.add_argument("--all", action="store_true", help="Run all six toolchains")
    parser.add_argument("--out", type=Path, help="Keep results in a new directory")
    parser.add_argument("--cc", default="cc")
    parser.add_argument("--cxx", default="c++")
    parser.add_argument("--rustc", default="rustc")
    parser.add_argument("--node", default="node")
    parser.add_argument("--iec-include", type=Path, help="MatIEC C header directory")
    parser.add_argument("--sanitize", action="store_true", help="Use ASan and UBSan for C and C++")
    options = parser.parse_args()
    options.suite = CHOICES if options.all else (options.suite or ["c99"])
    if len(set(options.suite)) != len(options.suite):
        parser.error("Choose each suite once")
    if "plc" in options.suite:
        if not options.iec_include:
            parser.error("The plc suite requires --iec-include")
        options.iec_include = options.iec_include.resolve()
    if options.out:
        work = options.out.resolve()
        work.mkdir(mode=0o700)
        report = verify(work, options)
        (work / "result.json").write_text(json.dumps(report, sort_keys=True) + "\n")
    else:
        with tempfile.TemporaryDirectory() as work:
            report = verify(Path(work), options)
    print(json.dumps(report, sort_keys=True))


if __name__ == "__main__":
    main()
