#!/usr/bin/env bash
# SPDX-License-Identifier: MIT
# Copyright (c) 2026 Natsuki Yamaguchi (Copull) | https://copull.ai
# https://github.com/copull-ai/proofs
set -euo pipefail
export LC_ALL=C
umask 077
cd "$(dirname "$0")/.."
work=$(mktemp -d "${TMPDIR:-/tmp}/proofs-bounds.XXXXXXXX")
trap 'rm -rf -- "$work"' EXIT
base=(-std=c99 -pedantic-errors -Wall -Wextra -Werror -Wconversion -Wsign-conversion)
# Optional arguments are certificate directory names.
targets=(degree-sensitivity/degree_sensitivity_cert lieb-oxford/lieb_oxford_cert
         sum-product/sum_product_energy_check class-group/class_group_rank_check
         reciprocal-fourier/verify sunflower-capacity/verify
         euler-hasse-selmer/bsd_euler_selmer_cert
         spin-exchange/spin_cert block-encoding/c99/block_shift_cert
         lattice-cohomology/c99/lattice_cohomology_cert
         fermion-hopping/c99/fermion_hopping_cert)
if (( $# )); then
    selected=()
    for name in "$@"; do
        found=0
        for target in "${targets[@]}"; do
            if [[ ${target%%/*} == "$name" ]]; then selected+=("$target"); found=1; fi
        done
        (( found )) || { echo "Unknown certificate $name" >&2; exit 2; }
    done
    targets=("${selected[@]}")
fi
expect_rejection() {
    local case_name=$1 reason=$2
    cat > "$work/invalid"
    if "$work/verify" "$work/invalid" > "$work/bad"; then
        echo "Unexpected acceptance of $case_name" >&2
        exit 1
    else
        test "$?" -eq 1
    fi
    grep -Fq CLASS_GROUP_RANK_FAIL "$work/bad"
    grep -Fq -- "$reason" "$work/bad"
}
for mode in regular ubsan; do
    flags=(-O2)
    if [[ $mode == ubsan ]]; then
        flags=(-O1 -g -fsanitize=undefined -fno-sanitize-recover=all)
    fi
    for target in "${targets[@]}"; do
        cc "${base[@]}" "${flags[@]}" "certificates/$target.c" -o "$work/verify"
        out=$work/$mode
        case "$target" in
            class-group/*)
                src=certificates/class-group
                input=$src/witness.txt
                test "$(wc -l < "$input")" -eq 1
                grep -Fq -- "$(cat "$input")" "$src/proof/ClassGroupRank11Rank3.lean"
                "$work/verify" "$input" > "$out"
                grep -Fq 'CLASS_GROUP_RANK_OK accepted=1 rejected=0' "$out"
                sed 's/956811767/956811768/' "$input" | expect_rejection coordinate 'not primitive'
                sed 's/89451,-54445,104553/9,5,956811767/' "$input" | expect_rejection duplicate 'nontrivial product'
                sed 's/^11|3|/9|3|/' "$input" | expect_rejection composite 'not an odd prime'
                sed 's/^11|3|/13|3|/' "$input" | expect_rejection order 'not principal'
                sed 's/|89451.*//' "$input" | expect_rejection truncated malformed
                printf '\n' | expect_rejection empty 'accepted=0 rejected=0'
                ;;
            degree-sensitivity/*)
                "$work/verify" > "$out"
                grep -Fq '52 checks, 0 unexpected' "$out"
                test "$(grep -c rejected "$out")" -eq 29 ;;
            lieb-oxford/*)
                "$work/verify" > "$out"
                grep -Fq '28 checks, 0 unexpected' "$out"
                test "$(grep -c rejected "$out")" -eq 17 ;;
            sum-product/*)
                "$work/verify" > "$out"
                grep -Fq 'RESULT PASS (failures: 0)' "$out" ;;
            reciprocal-fourier/*)
                "$work/verify" > "$out"
                grep -Eq '^ACCEPT B=58750877409459/50000000000000 leaves=[1-9][0-9]*$' "$out" ;;
            sunflower-capacity/*)
                "$work/verify" > "$out"
                printf '%s\n' 'ACCEPT C49>=15749384658/10000000000' | cmp - "$out" ;;
            euler-hasse-selmer/*|spin-exchange/*|block-encoding/*|lattice-cohomology/*|fermion-hopping/*)
                "$work/verify" > "$out" 2> "$work/err" || { cat "$work/err" >&2; exit 1; }
                test ! -s "$out" && test ! -s "$work/err" || {
                    echo "Unexpected output from $target" >&2
                    cat "$out" "$work/err" >&2
                    exit 1
                } ;;
        esac
        if [[ $mode == regular ]]; then
            cp "$out" "$work/${target%%/*}.regular"
        else
            cmp "$work/${target%%/*}.regular" "$out"
        fi
        printf '%s  %s  ' "$target" "$mode"
        if [[ -s $out ]]; then tail -n 1 "$out"; else echo "silent exit 0"; fi
    done
done
