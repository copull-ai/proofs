#!/usr/bin/env bash
# SPDX-License-Identifier: MIT
# Copyright (c) 2026 Natsuki Yamaguchi (Copull) | https://copull.ai
# https://github.com/copull-ai/proofs
set -euo pipefail
export LC_ALL=C
umask 077
cd "$(dirname "$0")/.."
work=$(mktemp -d "${TMPDIR:-/tmp}/proofs-bounds.XXXXXXXX")
work=$(cd "$work" && pwd -P)
trap 'rm -rf -- "$work"' EXIT
base=(-std=c99 -pedantic-errors -Wall -Wextra -Werror -Wconversion -Wsign-conversion)
# Optional arguments are certificate directory names.
targets=(degree-sensitivity/degree_sensitivity_cert lieb-oxford/lieb_oxford_cert
         sum-product/sum_product_energy_check class-group/class_group_rank_check
         reciprocal-fourier/verify sunflower-capacity/verify
         euler-hasse-selmer/bsd_euler_selmer_cert
         spin-exchange/spin_cert block-encoding/c99/block_shift_cert
         lattice-cohomology/c99/lattice_cohomology_cert
         fermion-hopping/c99/fermion_hopping_cert
         quantum-kernels/c99/quantum_kernels_cert
         reflected-factors/c99/reflected_factors_cert)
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
check_circuit_export() (
    # This gate tests the C99 exporter without installing circuit runtimes.
    mkdir "$work/export-$mode"
    cd "$work/export-$mode"
    "$work/verify" --report > "$work/report"
    printf '%s\n' '{"programs":23,"prefixes":97,"basis_columns":90,"matrix_entries":452,"clifford_programs":15,"signed_pauli_rows":432,"kraus_branches":2,"rejected_feedback_masks":3}' |
        cmp - "$work/report"
    if "$work/verify" --unknown 2> "$work/err"; then exit 1; else test "$?" -eq 2; fi
    grep -q '^usage:' "$work/err"
    "$work/verify" --emit
    files=(*)
    circuits=(*.qasm)
    [[ ${#files[@]} == 29 && ${#circuits[@]} == 24 ]]
    for file in exact.txt kernels.hpp kernels.py replay.cpp verify.py; do test -s "$file"; done
    for file in "${circuits[@]}"; do grep -Fxq 'OPENQASM 3.0;' "$file"; done
    grep -Fxq 'if (m) {' cleanup.qasm
    sha256sum -- "${files[@]}" > "$work/$mode.sha256"
    if "$work/verify" --emit 2> "$work/err"; then exit 1; else test "$?" -eq 1; fi
    grep -q '^export failed' "$work/err"
    sha256sum --quiet --strict --check "$work/$mode.sha256"
    if [[ $mode == ubsan ]]; then cmp "$work/regular.sha256" "$work/ubsan.sha256"; fi
    cat "$work/report"
)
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
                printf '%s\n' 'ACCEPT C49>=15861010844/10000000000' | cmp - "$out" ;;
            euler-hasse-selmer/*|spin-exchange/*|block-encoding/*|lattice-cohomology/*|fermion-hopping/*|\
            quantum-kernels/*|reflected-factors/*)
                "$work/verify" > "$out" 2> "$work/err" || { cat "$work/err" >&2; exit 1; }
                test ! -s "$out" && test ! -s "$work/err" || {
                    echo "Unexpected output from $target" >&2
                    cat "$out" "$work/err" >&2
                    exit 1
                } ;;
        esac
        if [[ $target == quantum-kernels/* ]]; then check_circuit_export; fi
        if [[ $mode == regular ]]; then
            cp "$out" "$work/${target##*/}.${target%%/*}.regular"
        else
            cmp "$work/${target##*/}.${target%%/*}.regular" "$out"
        fi
        printf '%s  %s  ' "$target" "$mode"
        if [[ -s $out ]]; then tail -n 1 "$out"; else echo "silent exit 0"; fi
    done
done
