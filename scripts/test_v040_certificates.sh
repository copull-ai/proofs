#!/usr/bin/env bash
# SPDX-License-Identifier: MIT
# Copyright (c) 2027 Natsuki Yamaguchi | https://copull.ai | https://github.com/copull-ai/proofs
set -euo pipefail
export LC_ALL=C
umask 077
cd "$(dirname "$0")/.."
work=$(mktemp -d "${TMPDIR:-/tmp}/proofs-v040.XXXXXXXX")
work=$(cd "$work" && pwd -P)
trap 'rm -rf -- "$work"' EXIT
cc=${CC:-cc}
strict=(-std=c99 -pedantic-errors -Wall -Wextra -Werror -Wconversion -Wsign-conversion -Wshadow -Wundef)
san=(-O1 -g -fsanitize=undefined -fno-sanitize-recover=all)

for mode in opt san; do
    if [[ $mode == opt ]]; then flags=("${strict[@]}" -O2); else flags=("${strict[@]}" "${san[@]}"); fi

    "$cc" "${flags[@]}" \
        certificates/qldpc-tilted-torus/c99/tilted_torus_cert.c \
        certificates/qldpc-tilted-torus/c99/tilted_scalar.c -o "$work/tilted"
    "$work/tilted" > "$work/tilted.out"

    "$cc" "${flags[@]}" certificates/qldpc-tilted-torus/c99/strip_structure.c -o "$work/strip"
    "$work/strip" < certificates/qldpc-tilted-torus/examples/218-2-17.txt > "$work/strip.out"
    "$work/strip" < certificates/qldpc-tilted-torus/examples/272-2-19.txt >> "$work/strip.out"
    "$cc" "${flags[@]}" certificates/qldpc-tilted-torus/c99/distinct.c -o "$work/distinct"
    "$cc" "${flags[@]}" certificates/qldpc-tilted-torus/c99/images.c -o "$work/images"

    "$cc" "${flags[@]}" certificates/qldpc-folded-ribbon/c99/diagonal_cover_cert.c -o "$work/diag"
    "$work/diag" --rows 8 > "$work/diag.out"
    "$cc" "${flags[@]}" \
        certificates/qldpc-folded-ribbon/c99/ribbon_scalar_test.c \
        certificates/qldpc-folded-ribbon/c99/ribbon_scalar.c -o "$work/rtest"
    "$work/rtest" > "$work/rtest.out"

    "$cc" "${flags[@]}" certificates/qldpc-bilayer-plates/c99/plates_bilayer_generate.c -o "$work/pgen"
    "$cc" "${flags[@]}" certificates/qldpc-bilayer-plates/c99/plates_bilayer_cert.c -o "$work/pcert"
    "$work/pgen" certificates/qldpc-bilayer-plates/examples/195-40-14.orbit > "$work/195.bilayer"
    "$work/pgen" certificates/qldpc-bilayer-plates/examples/234-27-14.orbit > "$work/234.bilayer"
    "$work/pcert" "$work/195.bilayer" "$work/234.bilayer" > "$work/plates.out"
    "$cc" "${flags[@]}" \
        certificates/qldpc-bilayer-plates/c99/plates_scalar_test.c \
        certificates/qldpc-bilayer-plates/c99/plates_scalar.c -o "$work/ptest"
    "$work/ptest" > "$work/ptest.out"

    "$cc" "${flags[@]}" certificates/qldpc-paired-presentations/c99/paired_gaps_cert.c -o "$work/gaps"
    "$work/gaps" < certificates/qldpc-paired-presentations/examples/624-104-26-x.css > "$work/gaps.out"
    "$cc" "${flags[@]}" \
        certificates/qldpc-paired-presentations/c99/paired_parity_test.c \
        certificates/qldpc-paired-presentations/c99/paired_presentations_scalar.c -o "$work/pparity"
    "$work/pparity" > "$work/pparity.out"
    "$cc" "${flags[@]}" certificates/qldpc-paired-presentations/c99/period_wide_cert.c -o "$work/pwide"
    "$work/pwide" 6 < certificates/qldpc-paired-presentations/examples/378-54-21.txt > "$work/pwide378.out"
    "$work/pwide" 6 < certificates/qldpc-paired-presentations/examples/576-100-24.txt > "$work/pwide576.out"
done
echo "ok  v0.40 tilted toric family, two-strip placements, ribbon covers, bilayer plates and paired presentations"
