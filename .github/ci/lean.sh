#!/usr/bin/env bash
# SPDX-License-Identifier: MIT
# Copyright (c) 2026 Natsuki Yamaguchi
# Keep the original digests and theorem lists when selecting a single module.
set -euo pipefail
export LEAN_NUM_THREADS=1 RAYON_NUM_THREADS=1
: "${PLAN:?}" "${JOBS:?}"
export PATH="$(lean --print-prefix)/bin:$PATH"
cc -std=c99 -D_XOPEN_SOURCE=700 -pedantic-errors -O2 -Wall -Wextra -Werror \
    scripts/verify_zero_axiom.c -o "$RUNNER_TEMP/verify_zero_axiom"
while read -r src; do
    echo "=== $src ==="
    folder=${src%/proof/*}
    mode=--nanoda
    case "$folder" in industrial-classic/*|physics/*|selected/*) mode=--leanchecker ;; esac
    files=("$folder"/proof/*.lean)
    root=$PWD
    if (( ${#files[@]} > 1 )); then
        root=$(mktemp -d "$PLAN/module.XXXXXXXX")
        cp lean-toolchain "$root/"
        mkdir -p "$root/scripts" "$root/$folder/proof"
        cp scripts/check_export.sh "$root/scripts/"
        cp "$src" "$root/$src"
        for record in receipts/originals.json spec/CATALOGUE_MANIFEST.json; do
            if [[ -f $folder/$record ]]; then
                mkdir -p "$root/$folder/${record%/*}"
                cp "$folder/$record" "$root/$folder/$record"
            fi
        done
        jq -e --arg key "proof/${src##*/}" '
            if .subjects[$key] then .subjects = {($key): .subjects[$key]}
            else error("Unlisted proof") end' \
            "$folder/proof/scope.json" > "$root/$folder/proof/scope.json"
    fi
    (cd "$root" && "$RUNNER_TEMP/verify_zero_axiom" "$mode" --strict-lexical --elegance --jobs "$JOBS" "$folder")
done < "$PLAN/lean"
