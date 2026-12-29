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
         molecular-block-encoding/c99/molecular_block_cert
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
check_silent() {
    "$work/verify" > "$out" 2> "$work/err" || { cat "$work/err" >&2; exit 1; }
    if [[ -s $out || -s $work/err ]]; then
        echo "Unexpected output from $target" >&2
        cat "$out" "$work/err" >&2
        exit 1
    fi
}
reject_usage() {
    if "$work/verify" "$@" > "$work/bad" 2> "$work/err"; then exit 1; else test "$?" -eq 2; fi
    test ! -s "$work/bad"
    grep -q '^usage:' "$work/err"
}
reject_export() {
    if "$work/verify" --emit > "$work/bad" 2> "$work/err"; then
        echo "Exporter accepted an existing output in $PWD" >&2
        exit 1
    else
        test "$?" -eq 1
    fi
    test ! -s "$work/bad"
    grep -q '^export failed' "$work/err"
}
check_circuit_export() (
    # Keep both exporters independent, even when running the full suite.
    local name=${target%%/*}
    local prefix=$work/$name.$mode
    local file
    local -a files circuits
    shopt -s nullglob dotglob
    cd "$(mktemp -d "$work/export.XXXXXXXX")"
    check_silent
    "$work/verify" --report > "$prefix.report" 2> "$work/err" || { cat "$work/err" >&2; exit 1; }
    test ! -s "$work/err"
    reject_usage --unknown
    reject_usage --emit --report
    files=(*)
    (( ${#files[@]} == 0 ))
    "$work/verify" --emit > "$work/stdout" 2> "$work/err" || { cat "$work/err" >&2; exit 1; }
    test ! -s "$work/stdout"
    test ! -s "$work/err"
    files=(*)
    circuits=(*.qasm)
    (( ${#files[@]} == ${#circuits[@]} + 5 ))
    for file in exact.txt kernels.hpp kernels.py replay.cpp verify.py "${circuits[@]}"; do
        [[ -f $file && ! -L $file && -s $file ]]
    done
    for file in "${circuits[@]}"; do grep -Fxq 'OPENQASM 3.0;' "$file"; done
    case "$name" in
        quantum-kernels)
            printf '%s\n' '{"programs":23,"prefixes":97,"basis_columns":90,"matrix_entries":452,"clifford_programs":15,"signed_pauli_rows":432,"kraus_branches":2,"rejected_feedback_masks":3}' |
                cmp - "$prefix.report"
            (( ${#circuits[@]} == 24 ))
            grep -Fxq 'if (m) {' cleanup.qasm ;;
        molecular-block-encoding)
            printf '%s\n' '{"programs":7,"static":5,"dynamic":2,"max_qubits":13,"lookup_high_bits":2,"lookup_low_bits":1,"lookup_rows":8,"addresses":64,"pauli_rows":9,"kraus_branches":6,"sector_dimension":6,"logical_dimension":1024,"valid_word_inputs":8388608,"rejected_masks":63,"outside_sector_witnesses":10,"l1_before":84,"l1_after":64,"dual_lower_bound":64,"unit":[3,128]}' |
                cmp - "$prefix.report"
            (( ${#circuits[@]} == 7 ))
            # Only discrete Clifford+T instructions, measurement and feedback.
            awk '
                /^\/\// || /^OPENQASM 3\.0;$/ || /^include "stdgates\.inc";$/ {next}
                /^qubit\[[0-9]+\] q;$/ || /^bit m[01];$/ {next}
                /^m[01] = measure q\[[0-9]+\];$/ || /^if \(m[01]\) \{$/ || /^\}$/ {next}
                /^[ ]*(x|y|z|h|s|sdg|t|tdg) q\[[0-9]+\];$/ {next}
                /^[ ]*c(x|z) q\[[0-9]+\], q\[[0-9]+\];$/ {next}
                {print "Unexpected instruction in " FILENAME " at line " FNR; exit 1}
            ' "${circuits[@]}"
            for file in lookup_feedback.qasm molecule_feedback.qasm; do
                grep -Fq 'm0 = measure ' "$file"
                grep -Fxq 'if (m0) {' "$file"
            done
            grep -Fq 'm1 = measure ' molecule_feedback.qasm
            grep -Fxq 'if (m1) {' molecule_feedback.qasm
            test "$(grep -c ' = measure ' lookup_feedback.qasm)" -eq 1
            test "$(grep -c ' = measure ' molecule_feedback.qasm)" -eq 2
            # Pin the complete export used in the published simulator comparisons.
            sha256sum --strict --check --quiet <<'EXPORTS'
ce50fcd88bee858d1eaadd3fdc388511c62ebff70395960666f06de044c0ece1  exact.txt
8f456363293c75a01b4071821402f4eea30a76774b3e102ca6cf6b5fc49c115d  fredkin.qasm
37cb8aa800079441ecefdc43c8962d875cd61f9b7fde7ac60a6d820454eea253  kernels.hpp
8791d1723247fb57b1c5af89c16c0a3013ad78d6c93b1b9c4a75f4483d0f93cb  kernels.py
ba2858eaadc86184f14325630b6ccaeb261126a3edebf08c24c252b27c2f70a0  lookup.qasm
409d4f709e2dcac5d467c448c54ef44b2de3e90d7011e2e9d2d2e70508297aa3  lookup_feedback.qasm
f1eb2d6585c3233947d7e5136cb1e7ce65415a31ede20497763ff7436340318c  molecule.qasm
25a732c4c606a114066d1d2eca58aad1dc87d00464bb8529222d2c9c8fc1196b  molecule_feedback.qasm
74bfeceda9c33a653d5e8f7209fc5c49d71132c8860fc963eefd49c59ac818c0  replay.cpp
2f88fe3db13aefd83f7b150a6fe9da56ae015d4100b7f37ea57808200de4b4c5  temporary_and.qasm
2810b6884377919797780535da9b31478b58e848230fb70d0669493c6646ff95  toffoli.qasm
75f8fd3dca3ac1d677aa5198691a3ebb53c8ec2a57416304110d9813c52f1397  verify.py
EXPORTS
            # Even a collision late in the file list must leave the directory unchanged.
            for file in "${files[@]}"; do
                (
                    cd "$(mktemp -d "$work/collision.XXXXXXXX")"
                    printf '%s\n' 'existing output' > "$file"
                    reject_export
                    files=(*)
                    [[ ${#files[@]} == 1 && ${files[0]} == "$file" ]]
                    printf '%s\n' 'existing output' | cmp - "$file"
                )
            done ;;
        *) exit 2 ;;
    esac
    sha256sum -- "${files[@]}" > "$prefix.sha256"
    reject_export
    sha256sum -- * | cmp - "$prefix.sha256"
    if [[ $mode == ubsan ]]; then
        cmp "$work/$name.regular.report" "$prefix.report"
        cmp "$work/$name.regular.sha256" "$prefix.sha256"
    fi
    cat "$prefix.report"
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
            euler-hasse-selmer/*|spin-exchange/*|block-encoding/*|lattice-cohomology/*|\
            fermion-hopping/*|reflected-factors/*) check_silent ;;
            quantum-kernels/*|molecular-block-encoding/*) check_circuit_export ;;
        esac
        if [[ $mode == regular ]]; then
            cp "$out" "$work/${target##*/}.${target%%/*}.regular"
        else
            cmp "$work/${target##*/}.${target%%/*}.regular" "$out"
        fi
        printf '%s  %s  ' "$target" "$mode"
        if [[ -s $out ]]; then tail -n 1 "$out"; else echo "silent exit 0"; fi
    done
done
