# SPDX-License-Identifier: MIT
# Copyright (c) 2026 Natsuki Yamaguchi
"""Check the C99 implementation by default. Choose --all for all six forms."""
import argparse
import hashlib
from itertools import product, zip_longest
import json
import os
from pathlib import Path
import runpy
import subprocess as sp
import tempfile

SRC = Path(__file__).resolve().parent
REF = runpy.run_path(str(SRC / "oracle.py"))
TOP, BIAS = REF["TOP"], REF["BIAS"]
STEP = REF["step"]
SUITES = ("c99", "cpp20", "rust", "plc", "rtl", "wasm")


def require(ok, message):
    if not ok:
        raise ValueError(message)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def validate_reference():
    for bad in (True, -1, 0.125, TOP + 1, None):
        for index in range(4):
            args = [1, 5, 1, 1]
            args[index] = bad
            try:
                STEP(*args)
            except ValueError:
                continue
            raise ValueError("Invalid input accepted")
    for x in (-BIAS, -32768, -1, 0, 32767, BIAS - 1):
        require(REF["decode"](REF["encode"](x)) == x, "Signed round trip")
    for bad in (-BIAS - 1, BIAS, True):
        try:
            REF["encode"](bad)
        except ValueError:
            continue
        raise ValueError("Invalid signed input accepted")


def sequences():
    for start, target in ((0, 255), (255, 0), (TOP, TOP - 255), (TOP - 255, TOP),
                          (BIAS - 128, BIAS + 127), (BIAS + 127, BIAS - 128)):
        yield start, [(target, TOP, 2)] * 258
    for start in (0, 1, BIAS - 1, BIAS, TOP - 1, TOP):
        yield start, [(TOP, 0, TOP), (TOP, 2, 0), (TOP, BIAS, 1), (0, 1, 0),
                      (0, 0, 1), (0, TOP, TOP), (start, 1, 1), (start, 0, 0)] * 32


def vectors():
    # Fields are reset, previous, target, rise, fall, expected.
    for row in REF["boundary_rows"]():
        yield 1, *row
    for row in product(range(16), repeat=4):
        yield 1, *row, STEP(*row)
    points = (0, 1, 2, 255, 256, 32767, 32768, 65535, 65536,
              BIAS - 2, BIAS - 1, BIAS, BIAS + 1, TOP - 1, TOP)
    grants = (0, 1, 2, 65536, BIAS, TOP)
    for row in product(points, points, grants, grants):
        yield 1, *row, STEP(*row)
    seed = 705
    for i in range(8192):
        words = []
        for _ in range(4):
            seed = (1664525 * seed + 1013904223) & TOP
            words.append(seed)
        a, b, c, d = words
        row = (a, a if i % 23 == 0 else b, 0 if i % 5 == 0 else c, 0 if i % 7 == 0 else d)
        yield 1, *row, STEP(*row)
    for start, commands in sequences():
        trace = list(REF["trace"](start, commands))
        for i, (a, (b, c, d), y) in enumerate(zip(trace[:-1], commands, trace[1:], strict=True)):
            yield int(i == 0), a, b, c, d, y


def fixtures():
    validate_reference()
    incoming, results = bytearray(), bytearray()
    count = feedback = 0
    for restart, a, b, c, d, y in vectors():
        # Check the clipping oracle against a direct event count and its bounds.
        expected = a + int(a < b and c != 0) - int(a > b and d != 0)
        require(y == expected and min(a, b) <= y <= max(a, b) and abs(y - a) <= 1,
                "Reference calculation failed")
        incoming.extend(f"{restart} {a:08x} {b:08x} {c:08x} {d:08x}\n".encode("ascii"))
        results.extend(f"{y:08x}\n".encode("ascii"))
        count += 1
        feedback += 1 - restart
    return bytes(incoming), bytes(results), count, feedback


def run(work, phase, command, data=b""):
    process = sp.run(command, input=data, capture_output=True, timeout=180, cwd=work,
                     env=dict(os.environ, TMPDIR=str(work)))
    (work / (phase + ".out")).write_bytes(process.stdout)
    (work / (phase + ".err")).write_bytes(process.stderr)
    if process.returncode:
        reason = (process.stderr or process.stdout)[-2000:].decode("utf-8", "replace")
        raise RuntimeError(f"{phase} returned {process.returncode}\n{reason}")
    return process.stdout


def exercise(work, suite, data, expected, options):
    target = work / suite
    target.mkdir(mode=0o700)
    program = target / "check"
    command = [program]
    if suite in ("c99", "cpp20"):
        opt = ["-O2"]
        if options.sanitize:
            opt = ["-O1", "-fno-omit-frame-pointer", "-fsanitize=address,undefined",
                   "-fno-sanitize-recover=all", "-no-pie"]
        flags = [*opt, "-Wall", "-Wextra", "-Werror", "-pedantic-errors"]
        if suite == "c99":
            build = [options.cc, "-std=c99", *flags, "-include", SRC / "c99/word.h",
                     SRC / "c99/word.c", SRC / "check.c"]
        else:
            build = [options.cxx, "-std=c++20", *flags, "-fno-rtti", "-fno-exceptions",
                     "-x", "c++", SRC / "check.c"]
        run(target, "compile", [*build, "-o", program])
    elif suite == "rust":
        flags = [options.rustc, "--edition=2021", "-Dwarnings", "-O", "-C", "overflow-checks=yes"]
        library = target / "libramp.rlib"
        run(target, "library", [*flags, "--crate-name=ramp", "--crate-type=rlib",
                                SRC / "rust/ramp.rs", "-o", library])
        run(target, "compile", [*flags, "--extern", f"ramp={library}",
                                SRC / "rust/check.rs", "-o", program])
    elif suite == "plc":
        run(target, "translate", ["iec2c", "-T", target, SRC / "plc/ramp.st"])
        run(target, "compile", [options.cc, "-std=gnu99", "-O2", "-Werror",
                                "-I", options.iec_include, "-I", target,
                                SRC / "plc/check.c", "-lm", "-o", program])
    elif suite == "rtl":
        (target / "input.txt").write_bytes(data)
        run(target, "compile", ["iverilog", "-g2012", "-s", "check", "-o", program,
                                SRC / "rtl/word.v", SRC / "rtl/check.v"])
        command = ["vvp", program]
    elif suite == "wasm":
        command = [options.node, SRC / "wasm/check.mjs"]
    else:
        raise ValueError("Unknown suite")
    actual = run(target, "run", command, b"" if suite == "rtl" else data)
    if actual != expected:
        first = next(i for i, (left, right) in enumerate(
            zip_longest(actual.splitlines(True), expected.splitlines(True)), 1) if left != right)
        raise ValueError(f"{suite} differs at row {first}")
    require(not (target / "run.err").read_bytes(), f"Unexpected diagnostics from {suite}")
    return {"status": "pass", "rows": data.count(b"\n"), "output_sha256": digest(actual)}


def verify(work, options):
    given, expected, count, feedback = fixtures()
    (work / "input.txt").write_bytes(given)
    (work / "expected.txt").write_bytes(expected)
    results = {s: exercise(work, s, given, expected, options) for s in options.suite}
    return {"status": "pass", "cases_per_suite": count, "inputs_sha256": digest(given),
            "feedback_per_suite": feedback, "expected_sha256": digest(expected),
            "sanitized": [s for s in options.suite if options.sanitize and s in ("c99", "cpp20")],
            "suites": results}


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--suite", nargs="+", choices=SUITES)
    group.add_argument("--all", action="store_true", help="Run all six toolchains")
    parser.add_argument("--out", type=Path, help="Keep results in a new directory outside the edition")
    parser.add_argument("--cc", default="cc")
    parser.add_argument("--cxx", default="c++")
    parser.add_argument("--rustc", default="rustc")
    parser.add_argument("--node", default="node")
    parser.add_argument("--iec-include", type=Path, help="MatIEC C header directory")
    parser.add_argument("--sanitize", action="store_true", help="ASan and UBSan for C and C++")
    options = parser.parse_args()
    options.suite = SUITES if options.all else (options.suite or ["c99"])
    if len(set(options.suite)) != len(options.suite):
        parser.error("Choose each suite once")
    if "plc" in options.suite:
        if not options.iec_include:
            parser.error("The plc suite requires --iec-include")
        options.iec_include = options.iec_include.resolve()
    os.umask(0o077)
    if options.out:
        work = options.out.resolve()
        if work.is_relative_to(SRC.parent):
            parser.error("Use a new directory outside the edition")
        work.mkdir(mode=0o700)
        report = verify(work, options)
        (work / "result.json").write_text(json.dumps(report, sort_keys=True) + "\n")
    else:
        with tempfile.TemporaryDirectory() as work:
            report = verify(Path(work), options)
    print(json.dumps(report, sort_keys=True))


if __name__ == "__main__":
    main()
