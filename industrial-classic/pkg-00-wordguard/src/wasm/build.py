# SPDX-License-Identifier: MIT
# Copyright (c) 2026 Natsuki Yamaguchi
"""Build the standalone WebAssembly module from the sibling C99 sources."""
import argparse
import hashlib
from pathlib import Path
import subprocess
import tempfile

EXPORTS = ("wg_equal_mask", "wg_choose", "wg_erase_word", "wg_scan", "wg_wipe", "__heap_base")


def build(out, clang, linker):
    source = Path(__file__).resolve().parents[1] / "c99" / "wordguard.c"
    with tempfile.TemporaryDirectory() as work:
        obj = Path(work) / "wordguard.o"
        binary = Path(work) / "wordguard.wasm"
        # Only these two C types are used. Select them from Clang's target
        # definitions to support freestanding toolchains without a libc.
        (Path(work) / "stddef.h").write_text("typedef __SIZE_TYPE__ size_t;\n")
        (Path(work) / "stdint.h").write_text("typedef __UINT32_TYPE__ uint32_t;\n")
        subprocess.run([
            clang, "--target=wasm32-unknown-unknown", "-std=c99", "-O2",
            "-ffreestanding", "-fno-builtin", "-nostdinc", "-I", work, "-Wall", "-Wextra", "-Werror",
            "-c", source, "-o", obj,
        ], check=True)
        args = [linker]
        if Path(linker).name != "wasm-ld":
            args.extend(["-flavor", "wasm"])
        subprocess.run([
            *args, "--threads=1", "--no-entry", "--strip-all", "--export-memory",
            "--initial-memory=131072", "--max-memory=131072",
            *("--export=" + name for name in EXPORTS), obj, "-o", binary,
        ], check=True)
        data = binary.read_bytes()
        if not data.startswith(b"\x00asm\x01\x00\x00\x00"):
            raise ValueError("Invalid WebAssembly header")
        with out.open("xb") as f:
            f.write(data)
        print(hashlib.sha256(data).hexdigest(), out.name)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("out", type=Path, help="New .wasm file")
    parser.add_argument("--clang", default="clang")
    parser.add_argument("--linker", default="wasm-ld", help="wasm-ld or ld.lld")
    args = parser.parse_args()
    build(args.out, args.clang, args.linker)
