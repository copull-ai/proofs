#!/usr/bin/env bash
# SPDX-License-Identifier: MIT
# Copyright (c) 2026 Natsuki Yamaguchi | https://copull.ai | https://github.com/copull-ai/proofs
# Replay the nine integer checks. No simulator or network access required.
set -euo pipefail
export LC_ALL=C
umask 077
cd "$(dirname "$0")/.."
root=$PWD
work=$(mktemp -d "${TMPDIR:-/tmp}/proofs-quantum.XXXXXXXX")
work=$(cd "$work" && pwd -P)
trap 'rm -rf -- "$work"' EXIT
base=(-std=c99 -pedantic-errors -Wall -Wextra -Werror -Wconversion -Wsign-conversion -Wshadow -Wundef)
sources=(
    spin-exchange/spin_cert.c
    block-encoding/c99/block_shift_cert.c
    lattice-cohomology/c99/lattice_cohomology_cert.c
    fermion-hopping/c99/fermion_hopping_cert.c
    quantum-kernels/c99/quantum_kernels_cert.c
    reflected-factors/c99/reflected_factors_cert.c
    molecular-block-encoding/c99/molecular_block_cert.c
    heavyweight-quantum/c99/heavyweight_quantum_cert.c
    kagome-nmr/c99/kagome_nmr_cert.c
)

check_export() (
    local program=$1 dest=$2 receipts=$3 count=$4
    mkdir "$dest"
    cd "$dest"
    "$program" --emit
    test "$(find . -type f | wc -l)" -eq "$((count + 1))"
    test "$(find . -type f -name '*.qasm' | wc -l)" -eq "$count"
    sha256sum --strict --quiet --check "$receipts/export.sha256"
    if "$program" --emit > "$dest.duplicate.out" 2> "$dest.duplicate.err"; then
        echo "Exporter accepted an occupied destination" >&2
        exit 1
    else
        test "$?" -eq 1
    fi
    grep -iFq 'export failed' "$dest.duplicate.err"
    sha256sum --strict --quiet --check "$receipts/export.sha256"
)

for mode in regular ubsan; do
    flags=(-O2)
    if [[ $mode == ubsan ]]; then
        flags=(-O1 -g -fsanitize=undefined -fno-sanitize-recover=all)
    fi
    for src in "${sources[@]}"; do
        slug=${src%%/*}
        stem=$work/$mode-$slug
        receipts=$root/certificates/$slug/receipts
        "${CC:-cc}" "${base[@]}" "${flags[@]}" "certificates/$src" -o "$stem"
        "$stem" > "$stem.out"
        case $slug in
            quantum-kernels|molecular-block-encoding)
                "$stem" --report > "$stem.report"
                cmp "$receipts/report.json" "$stem.report"
                count=24
                if [[ $slug == molecular-block-encoding ]]; then count=7; fi
                check_export "$stem" "$stem.files" "$receipts" "$count"
                ;;
            heavyweight-quantum)
                cmp "$receipts/report.ndjson" "$stem.out"
                ;;
            kagome-nmr)
                cmp "$receipts/report.json" "$stem.out"
                "$stem" --tables > "$stem.tables"
                if [[ $mode == ubsan ]]; then cmp "$work/regular-$slug.tables" "$stem.tables"; fi
                printf '{}\n' > "$stem.empty"
                if "$stem" --hamiltonians "$stem.empty" "$stem.empty" > "$stem.invalid" 2>&1; then
                    echo "Invalid spin tables accepted" >&2
                    exit 1
                else
                    test "$?" -eq 1
                fi
                ;;
        esac
        if [[ $mode == ubsan ]]; then cmp "$work/regular-$slug.out" "$stem.out"; fi
        printf 'ok  %s  %s\n' "$mode" "$slug"
    done
done

# One extra unit must invalidate the claimed optimum, even if the enumerator
# and scalar kernel have not changed.
sed 's/17351,498976,500000/17351,498977,500000/' \
    certificates/heavyweight-quantum/c99/heavyweight_quantum_cert.c > "$work/mutant.c"
"${CC:-cc}" "${base[@]}" -O2 "$work/mutant.c" -o "$work/mutant"
if "$work/mutant" > "$work/mutant.log" 2>&1; then
    echo "Incorrect optimum accepted" >&2
    exit 1
else
    test "$?" -eq 1
fi
grep -Fq 'preferred layout' "$work/mutant.log"
echo 'ok  incorrect lookup minimum rejected'
