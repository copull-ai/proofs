#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
# Copyright (c) 2026 Natsuki Yamaguchi
"""Compile Lean originals with Lean 4.36.0 and read the axioms of the theorems that the records name.

  verify_zero_axiom.py --all
  verify_zero_axiom.py selected/@01-lab-m01 ...

This public check covers: the source has the recorded digest, no import and nowhere the word axiom, it
compiles without diagnostics, and none of the theorems that the records of the edition name depends on an
axiom. These are all theorems under criteria and roots in the proof scope, the roots of each original and
the statements of the priority record. The public check does not repeat the complete constant ledger
or the independent kernel run.
"""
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

ROOT = Path(__file__).resolve().parent.parent
LEAN = "4.36.0"


def need(ok, what):
    if not ok:
        raise SystemExit("STOP " + what)


def lean(*arguments, **extra):
    # Lean started by elan takes its version from lean-toolchain in the working directory.
    return subprocess.run(["lean", *map(str, arguments)], cwd=ROOT, env={**os.environ, **extra}, capture_output=True, text=True)


def record(edition, name):
    path = edition / name
    return json.loads(path.read_text(encoding="utf-8")) if path.is_file() else {}


def named(edition):
    # Lean sources of an edition with their recorded digests and the theorems that its records name.
    need((edition / "proof/scope.json").is_file(), "no edition: %s" % edition)
    scope = record(edition, "proof/scope.json")
    names = [n for rows in scope.get("criteria", {}).values() for n in rows] + [row[0] for row in scope.get("roots", [])]
    table = {image["name"]: list(image["roots"]) for image in record(edition, "receipts/originals.json").get("images", [])}
    for source in record(edition, "spec/PRIORITY_CLAIM.json").get("sources", []):
        table[source["filename"]] += [statement["name"] for statement in source["signatures"]]
    rows = [(n, h, list(dict.fromkeys(table.get(n, names)))) for n, h in sorted(scope["subjects"].items()) if n.endswith(".lean")]
    need(rows and {n for n, _, _ in rows} == {"proof/" + p.name for p in (edition / "proof").glob("*.lean")},
         "Lean sources of %s differ from its record" % edition)
    return rows


def examine(edition):
    done = 0
    for name, digest, theorems in named(edition):
        source = edition / name
        raw = source.read_bytes()
        need(hashlib.sha256(raw).hexdigest() == digest, "%s differs from its recorded digest" % source)
        need(not re.search(r"\baxiom\b|(?<!zero-)\bimport\b", raw.decode("utf-8")), "import or axiom in %s" % source)
        need(theorems, "no theorem is named for %s" % source)
        with tempfile.TemporaryDirectory() as work:
            p = lean("-o", Path(work) / (source.stem + ".olean"), source)
            need(not p.returncode and not p.stdout.strip() and not p.stderr.strip(),
                 "diagnostics for %s\n%s" % (source, (p.stdout + p.stderr)[-2000:]))
            probe = Path(work) / "Probe.lean"
            probe.write_text("import " + source.stem + "\n" + "".join("#print axioms " + n + "\n" for n in theorems), encoding="utf-8")
            q = lean(probe, LEAN_PATH=work)
            need(not q.returncode and not q.stderr.strip() and q.stdout.split("\n") ==
                 ["'%s' does not depend on any axioms" % n for n in theorems] + [""],
                 "axiom report for %s\n%s" % (source, (q.stdout + q.stderr)[-2000:]))
        done += len(theorems)
    return done


def main():
    q = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    q.add_argument("--all", action="store_true", help="every edition of this tree")
    q.add_argument("editions", nargs="*", type=Path, help="edition folders")
    o = q.parse_args()
    if o.all == bool(o.editions):
        q.error("name edition folders or use --all")
    need(shutil.which("lean"), "Lean %s is needed and there is no `lean` on PATH" % LEAN)
    version = lean("--version")
    need(not version.returncode and "(version %s," % LEAN in version.stdout,
         "Lean %s is needed, found: %s" % (LEAN, (version.stdout + version.stderr).strip()[:200]))
    folders = sorted(p for shelf in ('industrial-classic', 'physics', 'selected') for p in (ROOT / shelf).iterdir()) if o.all else [e.resolve() for e in o.editions]
    if o.all:
        folders.append(ROOT / "pure-math")
    total = 0
    for edition in folders:
        n = examine(edition)
        total += n
        print("ok  %-44s %3d named theorems, no axiom" % (os.path.relpath(edition, ROOT), n), flush=True)
    need(total, "nothing was checked")
    print("verified", total, "named theorem occurrences in", len(folders), "folders")
    return 0


if __name__ == "__main__":
    sys.exit(main())