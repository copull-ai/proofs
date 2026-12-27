#!/usr/bin/env bash
# SPDX-License-Identifier: MIT
# Copyright (c) 2026 Natsuki Yamaguchi (Copull)
# https://copull.ai | https://github.com/copull-ai/proofs
# Check the fixed examples and compare two Linux builds.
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
units=(flight_gate abort_gate bytes record_vote)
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
shopt -s nullglob
records=("$ref"/*.json)
test "${#records[@]}" -eq 11
(cd "$ref" && sha256sum --strict -c - <<'HASHES'
3ab34bd43e1616bd58712f7285a74f5a09cb540eaaf0fcfaac34217dc5f5a453  active.json
6a3b15aac073612dbe3eae33b5c287fab47a2ccefc778549605c67b7b2d05d63  binding.json
c84c581c18ccd1ad23b64360645ec622dbb8cf2be57127ebad266880e4b15f82  cases.json
0b4a33263f11b0b7c4ffb171177c3958c54321e6cb87638fdcbc72830056bacc  edge.json
945e6520fe02ce72ddef365fe107559fb1d01b35419b5875858181f7b150a8b2  exact.json
b2660c7c37b6702c2c6e234e9a326d0ad2df2cb4b2c73581e82d51a982a1ca04  gust.json
7cdb725ef05a321a8c5cf40c81f32af96be3fa2cb86680e5a6108354d87755af  moment.json
cc39f4bacb94c3f9ca49cc621ec101dcd2f094fc4047033c93e01c72f68a2a8a  ray.json
895bed46160b6f91bd7acca3c6650dc82f506a8277fa4c1eb26ce256aab2c8e8  symmetric.json
ca200f715188550af6dd5255542bc0be75115bacede8f04fb08e774026d9c27a  transverse.json
21ee8303415bc5eae01ee7e9e7687b3abc37249d5a6f133f77705686e338c28c  variable.json
HASHES
)

# Work on isolated copies. Require the precise diagnostic for each change.
reject() {
    local file=$1 edit=$2 why=$3 status=0
    case "$edit" in
        absent) rm -- "$file" ;;
        null) printf '\0' >> "$file" ;;
        *) sed "$edit" "$ref/$file" > "$file" ;;
    esac
    ../check_examples > /dev/null 2> error.txt || status=$?
    if [[ $status != 1 ]] || ! grep -Fq "rejected at $why" error.txt; then
        printf 'Unexpected result for %s (%s)\n' "$file" "$why" >&2
        cat error.txt >&2
        exit 1
    fi
    printf '%s %s\n' "$file" "$why" >> ../changes.txt
    cp "$ref/$file" "$file"
}

check_changes() {
    mkdir changed
    cd changed
    cp "${records[@]}" .
    reject cases.json 's/"N":32/"N":31/' 'interval count'
    reject cases.json 's/"Z":2400000000/"Z":2400000001/' 'scales'
    reject cases.json 's/"reference"/"lateral_1"/' 'string literal'
    reject cases.json 's/"gate":0/"gate":23/' 'gate status'
    reject cases.json 's/"packet_valid":true/"packet_valid":false/' 'JSON syntax'
    reject cases.json 's/11693188/11693189/' 'discrete gate'
    reject cases.json 's/437500/437501/' 'discrete gate'
    reject cases.json 's/"fuel_sum":374182016/"fuel_sum":374182017/' 'base totals'
    reject cases.json 's/374181678080000/374181678080001/' 'base totals'
    reject cases.json 's/337920000/337920001/' 'base totals'
    reject cases.json 's/"reason":2/"reason":5/' 'report reason'
    reject cases.json 's/"witness":256000000/"witness":256000001/' 'inequality'
    reject gust.json 's/"bound":1869600000000/"bound":1869600000001/' 'inequality'
    reject gust.json 's/"d":\[0,0,0\]/"d":[1,0,0]/' 'empty direction'
    reject gust.json 's/"fuel_sum":0/"fuel_sum":1/' 'empty totals'
    reject edge.json 's/"constant_gate":23/"constant_gate":0/' 'constant status'
    reject edge.json 's/"affine_gate":0/"affine_gate":23/' 'affine status'
    reject edge.json 's/37395/9223372036854775807/' 'affine gate'
    reject edge.json 's/37408/-9223372036854775808/' 'affine gate'
    reject edge.json 's/11601616861888000/11601616861888001/' 'affine totals'
    reject edge.json 's/1160075112000/1160075112001/' 'affine totals'
    reject edge.json 's/37395/9223372036854775808/' 'integer range'
    reject edge.json 's/37395/-9223372036854775809/' 'integer range'
    reject edge.json 's/"z0":0/"z0":-0/' 'integer zero'
    reject edge.json 's/"z0":0/"z0":00/' 'integer zero'
    reject edge.json 's/"z0":0/"z0":0,"z0":0/' 'string literal'
    reject edge.json '$d' 'JSON syntax'
    reject edge.json '$a []' 'trailing data'
    reject active.json absent 'open'
    reject binding.json null 'embedded null'
    reject exact.json '1,$d' 'file size or read'
    cd ..
    test "$(wc -l < changes.txt)" -eq 31
    printf '  Fixed examples rejected %s file changes\n' "$(wc -l < changes.txt)"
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
    for driver in test_gfold test_gfold_boundaries test_gfold_affine test_gfold_widths; do
        build "$driver" flight_gate.o
        run_check "$driver"
    done
    build test_gfold_bytes bytes.o
    run_check test_gfold_bytes
    build test_gfold_records flight_gate.o bytes.o record_vote.o
    run_check test_gfold_records
    build test_abort abort_gate.o
    run_check test_abort
    build test_abort_decimal
    run_check test_abort_decimal
    build check_examples "$src/test_gfold_reference.c" "${objects[@]}"
    (cd "$ref"; "$work/$profile/check_examples") > examples.txt
    tail -n 1 examples.txt
    check_changes
    sha256sum ./test_*.txt examples.txt changes.txt > outputs.sha256
    test "$(wc -l < outputs.sha256)" -eq 10
done
cmp "$work/release/outputs.sha256" "$work/sanitized/outputs.sha256"
printf '%s\n' 'Powered descent checks passed. Both builds agree on all fixed records and tests.'
