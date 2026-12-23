# SPDX-License-Identifier: MIT
# Copyright (c) 2026 Natsuki Yamaguchi
"""Build the freestanding scalar Wasm module from the supplied C99 source."""
import argparse
import hashlib
from pathlib import Path
import subprocess
import tempfile


def build(path, cc, ld):
    source = Path(__file__).resolve().parents[1] / "c99" / "word.c"
    with tempfile.TemporaryDirectory() as work:
        root = Path(work)
        # No libc is used. Ask the target compiler for its exact unsigned word.
        (root / "stdint.h").write_text("typedef __UINT32_TYPE__ uint32_t;\n")
        subprocess.run([cc, "--target=wasm32-unknown-unknown", "-std=c99", "-O2",
                        "-ffreestanding", "-fno-builtin", "-nostdinc", "-I", root,
                        "-Wall", "-Wextra", "-Werror", "-c", source, "-o", "word.o"],
                       cwd=root, check=True)
        args = [ld]
        if Path(ld).name != "wasm-ld":
            args += ["-flavor", "wasm"]
        subprocess.run([*args, "--threads=1", "--no-entry", "--strip-all",
                        "-z", "stack-size=0", "--initial-memory=65536", "--max-memory=65536",
                        "--export=trism_word", "word.o", "-o", "ramp.wasm"],
                       cwd=root, check=True)
        data = (root / "ramp.wasm").read_bytes()
        if data[:8] != b"\0asm\1\0\0\0":
            raise ValueError("Invalid Wasm header")
        with path.open("xb") as stream:
            stream.write(data)
        print(hashlib.sha256(data).hexdigest(), path.name)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("out", type=Path, help="Name for a new file")
    parser.add_argument("--clang", default="clang")
    parser.add_argument("--linker", default="wasm-ld")
    options = parser.parse_args()
    build(options.out, options.clang, options.linker)
