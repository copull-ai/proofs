#!/usr/bin/env bash
# SPDX-License-Identifier: MIT
# Copyright (c) 2026 Natsuki Yamaguchi | https://copull.ai | https://github.com/copull-ai/proofs
# Compare the nine embedded scalar regions with fresh Lean compiler output.
set -euo pipefail
export LC_ALL=C
export LEAN_NUM_THREADS=1 RAYON_NUM_THREADS=1
umask 077
cd "$(dirname "$0")/.."
if [[ $# == 0 ]]; then
    work=$(mktemp -d "${TMPDIR:-/tmp}/proofs-slices.XXXXXXXX")
    trap 'rm -rf -- "$work"' EXIT
elif [[ $# == 2 && $1 == --out ]]; then
    mkdir -- "$2"
    work=$(cd "$2" && pwd -P)
else
    echo 'Usage: check_quantum_slices.sh [--out NEW_DIRECTORY]' >&2
    exit 2
fi
lean --version | grep -Fq '(version 4.36.0,'
cc -std=c99 -O2 -Wall -Wextra -Werror -pedantic-errors \
    scripts/slice_verbatim.c -o "$work/compare"
for slug in spin-exchange kagome-nmr block-encoding lattice-cohomology fermion-hopping quantum-kernels \
            reflected-factors molecular-block-encoding heavyweight-quantum; do
    folder=certificates/$slug
    src=("$folder"/proof/*.lean)
    checker=("$folder"/c99/*.c)
    if [[ $slug == spin-exchange ]]; then checker=("$folder"/spin_cert.c); fi
    test "${#src[@]}" -eq 1
    test "${#checker[@]}" -eq 1
    name=$(basename "${src[0]}" .lean)
    # Local names in generated C depend on the elaboration mode.
    flags=(-j1 -DElab.async=false)
    case $name in BlockEncodingShift|FermionHopping) flags=() ;; esac
    lean "${flags[@]}" --root="$folder/proof" -o "$work/$name.olean" \
        -c "$work/$name.c" "${src[0]}"
    "$work/compare" "${checker[0]}" "$work/$name.c"
done
# Alter one limit in an actual definition. The source and its compiled
# function remain unchanged. The resulting comparison must fail.
sed 's/= 20001ULL;/= 20002ULL;/' "${checker[0]}" > "$work/changed.c"
if "$work/compare" "$work/changed.c" "$work/$name.c" > "$work/negative.log" 2>&1; then
    echo "Changed width limit passed comparison" >&2
    exit 1
else
    test "$?" -eq 1
fi
grep -Fq 'l_SelectSwap_kernel' "$work/negative.log"
echo 'ok  changed width limit rejected'
