#!/usr/bin/env bash
# SPDX-License-Identifier: MIT
# Copyright (c) 2026 Natsuki Yamaguchi | https://copull.ai
# Check the published data and reject a tighter radius and an incomplete cover.
set -euo pipefail
export LC_ALL=C
cd "$(dirname "$0")/.."
work=$(mktemp -d "${TMPDIR:-/tmp}/proofs-spline.XXXXXXXX")
trap 'rm -rf -- "$work"' EXIT
base=(-std=c99 -pedantic-errors -Wall -Wextra -Werror -Wconversion -Wsign-conversion)
src=certificates/sign-uncertainty/verify_93_spline_record.c
check_change() {
    local rc=0
    "$work/spline" --mutate "$1" > "$work/negative" 2>&1 || rc=$?
    test "$rc" -eq 1
    grep -Fxq "negative control $1, expecting rejection" "$work/negative"
    grep -Eq "^$2 +.* FAIL$" "$work/negative"
    test "$(tail -n1 "$work/negative")" = 'RESULT FAIL'
}
for mode in strict sanitized; do
    flags=(-O2)
    if [[ $mode == sanitized ]]; then
        flags=(-O1 -g -fsanitize=undefined -fno-sanitize-recover=all)
    fi
    cc "${base[@]}" "${flags[@]}" "$src" -o "$work/spline"
    "$work/spline" > "$work/accepted"
    test "$(grep -c ' PASS$' "$work/accepted")" -eq 14
    test "$(tail -n1 "$work/accepted")" = 'RESULT PASS: V0, V1, V2, V3 hold and r^2 = lambda / (2 pi) < 0.3032204061'
    check_change 6 R
    grep -Eq '^R +10\^10 r\^2 < 3032204060, .* FAIL$' "$work/negative"
    grep -Eq '^R +10\^10 r\^2 < 3032204061, .* PASS$' "$work/accepted"
    check_change 12 V2b
    for argument in '' '0' '1x' '-1' '+1' '01' '13' '4294967297'; do
        rc=0
        "$work/spline" --mutate "$argument" > "$work/bad" 2>&1 || rc=$?
        test "$rc" -eq 2
        grep -q '^usage: ' "$work/bad"
    done
    cat "$work/accepted"
done
