#!/usr/bin/env bash
# SPDX-License-Identifier: MIT
# Copyright (c) 2026 Natsuki Yamaguchi | https://copull.ai
# Check the three integer examples on the published inputs and corrupted controls.
set -euo pipefail
export LC_ALL=C
cd "$(dirname "$0")/../certificates"
work=$(mktemp -d "${TMPDIR:-/tmp}/proofs-c99.XXXXXXXX")
trap 'rm -rf -- "$work"' EXIT
base=(-std=c99 -pedantic-errors -Wall -Wextra -Werror -Wconversion -Wsign-conversion)
hermite=sign-uncertainty/proof/SignUncertaintyHermiteFull.lean
overlap=erdos-overlap/proof/ErdosOverlapPure.lean
sed 's/nat_lit 3159840699473852523/nat_lit 0/' "$hermite" > "$work/hermite.lean"
sed 's/def peakAt : Nat := 698/def peakAt : Nat := 699/' "$overlap" > "$work/overlap.lean"
sed 's/6400/6332/' dense-polynomial/instance.txt > "$work/width"
sed 's/3 2 6400/2 2 6400/' dense-polynomial/instance.txt > "$work/weight"

cat > "$work/dense.expected" <<'END'
degree 612628193639826002555000001
support at most 24743548048837
squared bound 612243170045105309737052569
192 terms, one distinguished weight, 225 square groups, PASS
END
echo 'Hermite: 183 intervals, 8967 leading words, minimum slack 509316950884390' > "$work/hermite.expected"
echo 'Overlap: 768 cells, unit mass, 1535 knots, unique maximum at 698, ratio < 0.3808713669' > "$work/overlap.expected"

reject_input() {
    local rc=0
    "$@" > "$work/rejected" 2>&1 || rc=$?
    if [[ $rc != 1 ]] || grep -q 'runtime error:' "$work/rejected"; then
        cat "$work/rejected" >&2
        echo "Expected a rejected input (status 1), got status $rc" >&2
        exit 1
    fi
}
for mode in strict sanitized; do
    flags=(-O2)
    if [[ $mode == sanitized ]]; then
        flags=(-O1 -g -fsanitize=undefined -fno-sanitize-recover=all)
    fi
    cc "${base[@]}" "${flags[@]}" dense-polynomial/check.c -o "$work/dense"
    cc "${base[@]}" "${flags[@]}" sign-uncertainty/SignUncertaintyHermiteFull_kernel.c -o "$work/hermite"
    cc "${base[@]}" "${flags[@]}" erdos-overlap/overlap_check.c -o "$work/overlap"
    "$work/dense" < dense-polynomial/instance.txt | tee "$work/output" | cmp "$work/dense.expected" -
    "$work/hermite" "$hermite" > "$work/hermite.out"
    "$work/overlap" "$overlap" > "$work/overlap.out"
    cmp "$work/hermite.expected" "$work/hermite.out"
    cmp "$work/overlap.expected" "$work/overlap.out"
    cat "$work/output" "$work/hermite.out" "$work/overlap.out"
    reject_input "$work/dense" < "$work/width"
    reject_input "$work/dense" < "$work/weight"
    reject_input "$work/hermite" "$work/hermite.lean"
    reject_input "$work/overlap" "$work/overlap.lean"
    echo "Three integer checks and four negative controls passed ($mode)"
done
