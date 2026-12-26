#!/usr/bin/env bash
# SPDX-License-Identifier: MIT
# Copyright (c) 2026 Natsuki Yamaguchi | https://copull.ai | https://github.com/copull-ai/proofs
# Linux x86-64, GCC and support for 32-bit ELF execution. No multilib libc needed.
set -euo pipefail
tmp=$(mktemp -d "${TMPDIR:-/tmp}/scalar.XXXXXXXX")
trap 'rm -rf -- "$tmp"' EXIT
flags=(-std=c99 -pedantic-errors -Wall -Wextra -Werror -Wconversion -Wsign-conversion)
cc "${flags[@]}" -O2 scripts/test_scalar_shim.c -o "$tmp/native"
"$tmp/native"
# A freestanding i386 process only needs an entry point and the exit system call.
cc -m32 "${flags[@]}" -ffreestanding -fno-stack-protector -fno-pie -O1 \
    -c scripts/test_scalar_shim.c -o "$tmp/ilp32.o"
cc -m32 -nostdlib -static -no-pie "$tmp/ilp32.o" -x assembler -o "$tmp/ilp32" - <<'ASM'
.text
.global _start
_start:
    call main
    movl %eax, %ebx
    movl $1, %eax
    int $0x80
.section .note.GNU-stack,"",@progbits
ASM
"$tmp/ilp32"
echo "Scalar adapter passed native and i386 tests"
