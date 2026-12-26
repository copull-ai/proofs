#!/usr/bin/env bash
# SPDX-License-Identifier: MIT
# Copyright (c) 2026 Natsuki Yamaguchi (Copull)
# https://copull.ai | https://github.com/copull-ai/proofs
# Compare the hosted tests and example files across two builds on Linux.
set -euo pipefail
export LC_ALL=C
umask 077
cd "$(dirname "$0")/.."
src=$PWD/certificates/rocket-landing/c99
ref=$PWD/certificates/rocket-landing/examples
work=$(mktemp -d "${TMPDIR:-/tmp}/proofs-descent.XXXXXXXX")
work=$(cd "$work" && pwd -P)
trap 'rm -rf -- "$work"' EXIT
export TMPDIR="$work"
common=(-std=c99 -pedantic-errors -Wall -Wextra -Werror -Wconversion -Wsign-conversion)
bare=(-ffreestanding -fno-builtin -fno-stack-protector -nostdlib)
units=(flight_gate int_solver abort_gate symmetric moment bytes record_vote)
build() {
    local driver=$1
    shift
    gcc "${common[@]}" "${opts[@]}" "$src/$driver.c" "$@" -o "$driver"
}
run_check() {
    "./$1" > "$1.txt"
    test -s "$1.txt"
    printf '  %s: ' "$1"
    tail -n 1 "$1.txt"
}
emit_check() {
    local file=$1
    shift
    ./emit_gfold_cases "$@" > "$file.json"
    cmp "$file.json" "$ref/$file.json"
}
for profile in release sanitized; do
    mkdir "$work/$profile"
    cd "$work/$profile"
    printf 'Checking powered descent (%s)\n' "$profile"
    opts=(-O3)
    if [[ $profile == sanitized ]]; then
        opts=(-O1 -g '-fsanitize=undefined,address' -fno-sanitize-recover=all -fno-omit-frame-pointer -fno-pie)
        export ASAN_OPTIONS=halt_on_error=1:detect_leaks=1
        export UBSAN_OPTIONS=halt_on_error=1:print_stacktrace=1
    fi
    objects=()
    for unit in "${units[@]}"; do
        gcc "${common[@]}" "${opts[@]}" "${bare[@]}" -c "$src/gfold_$unit.c" -o "$unit.o"
        objects+=("$unit.o")
    done
    if [[ $profile == release ]]; then
        ld -r -o flight.o "${objects[@]}"
        nm -u flight.o > undefined.txt
        if [[ -s undefined.txt ]]; then
            cat undefined.txt >&2
            exit 1
        fi
    else
        opts+=(-no-pie)
    fi
    build test_gfold -DGFOLD_WITH_SOLVER -DGFOLD_TRACE flight_gate.o int_solver.o
    build test_gfold_boundaries flight_gate.o int_solver.o
    build test_abort_decimal
    build test_gfold_reference flight_gate.o int_solver.o
    build test_solver_vote flight_gate.o int_solver.o
    build test_gfold_widths -DGFOLD_WIDTH_WITNESSES flight_gate.o
    build test_abort abort_gate.o
    gcc "${common[@]}" "${opts[@]}" -DGFOLD_WITH_SOLVER "$src/test_abort.c" \
        abort_gate.o flight_gate.o int_solver.o -o test_abort_full
    build test_edge flight_gate.o moment.o
    build test_affine_limit
    build test_gfold_bytes -DGFOLD_WITH_SYMMETRIC bytes.o record_vote.o flight_gate.o int_solver.o symmetric.o
    build test_gfold_records flight_gate.o bytes.o record_vote.o
    for driver in test_symmetric test_gfold_affine; do
        build "$driver" flight_gate.o int_solver.o symmetric.o
    done
    # Some drivers include an implementation directly to exercise internal functions.
    for driver in test_gfold_solver test_bounded test_varying test_polar test_solver_ranges test_moment; do
        build "$driver" flight_gate.o
    done
    for driver in test_gfold test_gfold_boundaries test_abort_decimal test_gfold_reference \
            test_solver_vote test_gfold_widths test_abort test_abort_full test_edge test_affine_limit \
            test_gfold_bytes test_gfold_records test_symmetric test_gfold_affine test_gfold_solver \
            test_bounded test_varying test_polar test_solver_ranges test_moment; do
        run_check "$driver"
    done
    for mode in b a s; do
        ./test_gfold_bytes "$mode" > "record-$mode.bin"
        test -s "record-$mode.bin"
    done
    ./test_gfold_solver t > active_trace.tsv
    cmp active_trace.tsv "$ref/active_trace.tsv"
    for driver in emit_edge emit_moment; do
        build "$driver" flight_gate.o moment.o symmetric.o
    done
    build emit_symmetric flight_gate.o int_solver.o symmetric.o
    for name in edge moment symmetric; do
        "./emit_$name" > "$name.json"
        cmp "$name.json" "$ref/$name.json"
    done
    build emit_gfold_cases flight_gate.o int_solver.o
    emit_check cases
    emit_check active a
    emit_check binding b
    emit_check exact x
    emit_check gust g
    emit_check ray r
    emit_check variable v
    emit_check transverse d
    sha256sum ./test_*.txt ./*.json ./*.bin active_trace.tsv > outputs.sha256
    test "$(wc -l < outputs.sha256)" -eq 35
done
cmp "$work/release/outputs.sha256" "$work/sanitized/outputs.sha256"
printf '%s\n' 'Powered descent checks passed. Both builds match the examples and each other.'
