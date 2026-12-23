# SPDX-License-Identifier: MIT
# Copyright (c) 2026 Natsuki Yamaguchi
"""Build the freestanding SHA-256 WebAssembly module from C99 sources."""
from argparse import ArgumentParser
from hashlib import sha256
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory


def build(path, cc, ld):
    root = Path(__file__).resolve().parent
    with TemporaryDirectory() as work:
        d = Path(work)
        # Exact target types, including bounds, for a compiler without libc.
        (d / "stddef.h").write_text("typedef __SIZE_TYPE__ size_t;\n#define NULL ((void *)0)\n")
        (d / "stdint.h").write_text("typedef __UINT8_TYPE__ uint8_t;\n"
                                    "typedef __UINT32_TYPE__ uint32_t;\n"
                                    "#define SIZE_MAX __SIZE_MAX__\n")
        (d / "limits.h").write_text("#define CHAR_BIT __CHAR_BIT__\n"
                                    "#define UINT_MAX (2u * __INT_MAX__ + 1u)\n")
        objects = []
        for stem in ("sha256", "wasm_bridge"):
            inputs = root if stem == "wasm_bridge" else root.parent / "c99"
            obj = d / (stem + ".o")
            run([cc, "--target=wasm32-unknown-unknown", "-std=c99", "-O2",
                 "-ffreestanding", "-fno-builtin", "-nostdinc", "-I", d, "-I", root.parent / "c99",
                 "-Wall", "-Wextra", "-Werror", "-c", inputs / (stem + ".c"), "-o", obj],
                check=True)
            objects.append(obj)
        result = d / "module.wasm"
        linker = [ld] if Path(ld).name.startswith("wasm-ld") else [ld, "-flavor", "wasm"]
        run([*linker, "--no-entry", "--strip-all", "--threads=1", "--export-memory",
             "--initial-memory=196608", "--max-memory=196608",
             "--export=sha_input", "--export=sha_init", "--export=sha_update",
             "--export=sha_final", *objects, "-o", result], check=True)
        data = result.read_bytes()
        if data[:8] != b"\x00asm\x01\x00\x00\x00":
            raise ValueError("Invalid WebAssembly header")
        with path.open("xb") as dest:
            dest.write(data)
        print(sha256(data).hexdigest(), path.name)


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("out", type=Path, help="new .wasm file")
    cli.add_argument("--clang", default="clang")
    cli.add_argument("--linker", default="wasm-ld", help="wasm-ld or ld.lld")
    args = cli.parse_args()
    build(args.out, args.clang, args.linker)
