#!/usr/bin/env bash
# SPDX-License-Identifier: MIT
# Copyright (c) 2026 Natsuki Yamaguchi | https://copull.ai | https://github.com/copull-ai/proofs
# Optional audit of two optimized LLVM functions on x86-64 Linux.
set -euo pipefail
export LC_ALL=C
umask 077
cd "$(dirname "$0")/.."
if [[ $# == 0 ]]; then
    work=$(mktemp -d "${TMPDIR:-/tmp}/proofs-ir.XXXXXXXX")
    trap 'rm -rf -- "$work"' EXIT
elif [[ $# == 2 && $1 == --out ]]; then
    mkdir -- "$2"
    work=$(cd "$2" && pwd -P)
else
    echo 'Usage: check_cone_ir.sh [--out NEW_DIRECTORY]' >&2
    exit 2
fi
p=certificates/ndjson-slicer
compiler=${CLANG:-clang}
rust=${RUSTC:-rustc}
solver=${Z3:-z3}
"$compiler" --version | grep -F 'clang version 23.1.1'
"$rust" --version | grep -F 'rustc 1.98.0'
"$solver" -version
"$compiler" -std=c99 -O2 -ffreestanding -fno-builtin -S -emit-llvm \
    "$p/c99/export_cone_slicer_kernel.c" -o "$work/c.ll"
"$rust" --edition 2021 --crate-type=lib -D warnings -O -C panic=abort --emit=llvm-ir \
    "$p/rust/export_cone_slicer.rs" -o "$work/rust.ll"
"$rust" --edition 2021 -D warnings -O "$p/rust/verify_scalar_ir.rs" -o "$work/query"
cd "$work"
./query c.ll rust.ll > compare.smt2
echo '2e6feae978ae17c3fdc93123d31975d085fe4ac23f1772f358879f2e4ee93cc7  compare.smt2' | sha256sum -c -
printf 'unsat\nunsat\nunsat\nunsat\nunsat\nsat\n' > expected
"$solver" compare.smt2 > result
cmp expected result
# Lower the expression limit in only the C function. This must change
# both the cross-language comparison and the comparison with the model.
sed 's/1073741823/1073741822/g' c.ll > smaller.ll
./query smaller.ll rust.ll > smaller.smt2
"$solver" smaller.smt2 > smaller.out
printf 'unsat\nunsat\nsat\nsat\nunsat\nsat\n' > changed
cmp changed smaller.out
sed 's/shl nuw nsw/unknown nuw nsw/' c.ll > unsupported.ll
if ./query unsupported.ll rust.ll > bad.smt2 2> bad.log; then
    echo 'Unknown operation accepted' >&2
    exit 1
fi
grep -Fq 'unsupported scalar instruction' bad.log
printf 'Scalar IR agrees with the model. Both controls passed.\n'
