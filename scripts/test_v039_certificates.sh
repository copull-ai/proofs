#!/usr/bin/env bash
# SPDX-License-Identifier: MIT
# Copyright (c) 2026 Natsuki Yamaguchi | https://copull.ai | https://github.com/copull-ai/proofs
set -euo pipefail
export LC_ALL=C
umask 077
cd "$(dirname "$0")/.."
work=$(mktemp -d "${TMPDIR:-/tmp}/proofs-v039.XXXXXXXX")
work=$(cd "$work" && pwd -P)
trap 'rm -rf -- "$work"' EXIT
cc=${CC:-cc}
strict=(-std=c99 -pedantic-errors -Wall -Wextra -Werror -Wconversion -Wsign-conversion -Wshadow -Wundef)
san=(-O1 -g -fsanitize=undefined -fno-sanitize-recover=all)

for mode in opt san; do
    if [[ $mode == opt ]]; then flags=("${strict[@]}" -O2); else flags=("${strict[@]}" "${san[@]}"); fi

    "$cc" "${flags[@]}" certificates/qldpc-bounds/c99/qldpc_bounds_cert.c -o "$work/bounds"
    "$work/bounds" boundary > "$work/bounds.out"
    "$work/bounds" spectrum >> "$work/bounds.out"

    "$cc" "${flags[@]}" certificates/qldpc-square-cover/c99/square_cover_cert.c -o "$work/square"
    "$work/square" < certificates/qldpc-square-cover/examples/38-2-7.txt > "$work/square.out"
    "$work/square" < certificates/qldpc-square-cover/examples/190-10-7.txt >> "$work/square.out"

    "$cc" "${flags[@]}" certificates/qldpc-bilayer/c99/bilayer_generate.c -o "$work/bgen"
    "$cc" "${flags[@]}" certificates/qldpc-bilayer/c99/bilayer_cert.c -o "$work/bcert"
    "$work/bgen" certificates/qldpc-bilayer/examples/200-25-11.orbit > "$work/200.bilayer"
    "$work/bgen" certificates/qldpc-bilayer/examples/216-24-13.orbit > "$work/216.bilayer"
    "$work/bcert" "$work/200.bilayer" "$work/216.bilayer" > "$work/bilayer.out"

    "$cc" "${flags[@]}" certificates/qldpc-unrestricted/c99/css_cert.c -o "$work/css"
    "$work/css" 4 < certificates/qldpc-unrestricted/examples/300-50-16-x.css > "$work/css.out"
    "$cc" "${flags[@]}" certificates/qldpc-unrestricted/c99/parity_test.c \
        certificates/qldpc-unrestricted/c99/unrestricted_parity_scalar.c -o "$work/parity"
    "$work/parity" > "$work/parity.out"

    "$cc" "${flags[@]}" certificates/ftqc-fullstack-system/c99/ftqc_fullstack_cert.c -o "$work/ftqc"
    "$work/ftqc" < certificates/ftqc-fullstack-system/examples/520-104-20.ftc > "$work/ftqc.out"

    "$cc" "${flags[@]}" -DCHECK_LEAN \
        certificates/heighted-place-marks/c99/heighted_place_mark_cert.c \
        certificates/heighted-place-marks/c99/heighted_place_mark_scalar.c -o "$work/marks"
    test "$("$work/marks" --test 4 2 2 5)" = "1"
    test "$("$work/marks" --test 4 2 2 6)" = "0"
    if [[ $mode == opt ]]; then
        "$work/marks" > "$work/marks.out"
        grep -Fxq "Linked scalar agrees on all tested arguments." "$work/marks.out"
        grep -Fxq "All finite checks passed." "$work/marks.out"
    fi

    "$cc" "${flags[@]}" certificates/gln-rh-spine/c99/mellin_residue_cert.c -o "$work/mellin"
    "$work/mellin" --self-test > "$work/mellin.out"
    "$work/mellin" --integer < certificates/gln-rh-spine/examples/strict.txt >> "$work/mellin.out"
    "$work/mellin" --check < certificates/gln-rh-spine/examples/lower-bound.txt >> "$work/mellin.out"
    rc=0; "$work/mellin" --integer < certificates/gln-rh-spine/examples/equality.txt >/dev/null || rc=$?
    test "$rc" -eq 3
    rc=0; "$work/mellin" --integer < certificates/gln-rh-spine/examples/uncovered.txt >/dev/null 2>&1 || rc=$?
    test "$rc" -eq 2

    "$cc" -D_XOPEN_SOURCE=700 "${flags[@]}" certificates/gln-rh-spine/c99/ndjson_spine_extractor.c -o "$work/spine"
    "$cc" -D_XOPEN_SOURCE=700 "${flags[@]}" certificates/gln-rh-spine/c99/tests/test_spine.c -o "$work/test_spine"
    rm -rf "$work/spine_run"
    mkdir -p "$work/spine_run/.test-output"
    cp -r certificates/gln-rh-spine/data certificates/gln-rh-spine/tests "$work/spine_run/"
    (cd "$work/spine_run" && "$work/test_spine" > "$work/spine.out")
done
echo "ok  v0.39 stabilizer bounds, non-CSS certificates, full-stack worksheet, place-mark threshold and RH30 spine"
