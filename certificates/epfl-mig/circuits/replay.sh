#!/bin/sh
# SPDX-License-Identifier: MIT
set -eu
umask 077
export LC_ALL=C
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd -P)
cd "$here"
out=$(mktemp -d "${TMPDIR:-/tmp}/circuit.XXXXXXXX")
echo "Replay directory $out"
case ${1:-all} in all|short|log2|sin|mem_ctrl|div|sqrt) mode=${1:-all};; *) echo "Choose all, short or one circuit name" >&2;exit 2;; esac
digest() {
    if command -v sha256sum >/dev/null 2>&1;then sha256sum -c "$1" >"$2"
    else shasum -a 256 -c "$1" >"$2";fi
}
digest SHA256SUMS "$out/before"
c99() {
    if [ "${SANITIZE:-0}" = 1 ];then set -- -fsanitize=undefined -fno-sanitize-recover=all "$@";fi
    "${CC:-cc}" -std=c99 -O3 -Wall -Wextra -Werror -pedantic-errors -Wconversion -Wsign-conversion "$@"
}
for p in pins compare all24 all32;do
    c99 src/net.c src/majority.c "src/$p.c" -o "$out/$p"
done
c99 src/rup.c -o "$out/rup"
reject() {
    control="$1"; shift
    if "$@" >"$tmp/$control.stdout" 2>"$tmp/$control.stderr"; then echo "Bad control accepted $control" >&2;exit 1;fi
    grep -Eq '^(DIFFER |Rejected |mismatch at input )' "$tmp/$control.stderr"
}
for name in sin mem_ctrl div sqrt log2;do
    case "$mode" in all|short|"$name") :;; *) continue;; esac
    tmp="$out/$name"
    mkdir "$tmp"
    ref="$here/$name/reference.blif"
    cand="$here/$name/network.v"
    echo "Checking $name"
    "$out/pins" "$ref" "$cand" "$tmp/pins.tsv" "$tmp/metrics.tsv"
    cmp "$tmp/pins.tsv" "$name/pins.tsv"
    cmp "$tmp/metrics.tsv" "$name/metrics.tsv"
    sed '1s/x0 , x1 /x1 , x0 /' "$cand" >"$tmp/swapped.v"
    reject order "$out/pins" "$ref" "$tmp/swapped.v" "$tmp/bad.tsv" "$tmp/report.tsv"
    sed '/^  assign y0 = /{s/= ~/= @/;s/= \([xn]\)/= ~\1/;s/= @/= /;}' "$cand" >"$tmp/flipped.v"
    if [ "$name" = log2 ];then
        reject flip "$out/all32" "$ref" "$tmp/flipped.v" 0 1
        grep -q '^DIFFER x=00000000 bit=0$' "$tmp/flip.stderr"
        if [ "$mode" = short ];then
            "$out/all32" "$ref" "$cand" 0 1
            "$out/all32" "$ref" "$cand" 16383 16384
            echo "Sample only for log2"
        else
            "$out/all32" "$ref" "$cand" >"$tmp/full.log"
            grep -x 'ACCEPT groups 0 16384 of 16384 inputs 4294967296 outputs 32 cells [0-9][0-9]*' "$tmp/full.log"
        fi
    else
        "$out/compare" mig "$ref" "$cand" "$tmp/problem.cnf"
        gzip -cd "$name/proof.lrat.gz" >"$tmp/proof.lrat"
        (cd "$tmp";digest "$here/$name/replay.sha256" inputs)
        "$out/rup" proof "$tmp/problem.cnf" "$tmp/proof.lrat" >"$tmp/success.log"
        grep '^UNSAT .*final empty ' "$tmp/success.log"
        "$out/compare" mig "$ref" "$tmp/flipped.v" "$tmp/wrong.cnf" >"$tmp/flip.log"
        reject flip "$out/rup" proof "$tmp/wrong.cnf" "$tmp/proof.lrat"
        head -c 1024 "$tmp/proof.lrat" >"$tmp/truncated.lrat"
        reject truncated "$out/rup" proof "$tmp/problem.cnf" "$tmp/truncated.lrat"
        if [ "$name" = sin ];then
            "$out/all24" "$ref" "$cand"
            reject bit "$out/all24" "$ref" "$tmp/flipped.v"
        fi
    fi
done
digest SHA256SUMS "$out/after"
cmp "$out/before" "$out/after"
echo "Completed $mode with negative controls"
