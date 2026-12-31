#!/usr/bin/env bash
# SPDX-License-Identifier: MIT
# Copyright (c) 2026 Natsuki Yamaguchi | https://copull.ai | https://github.com/copull-ai/proofs
set -euo pipefail
export LC_ALL=C
umask 077
cd "$(dirname "$0")/.."
work=$(mktemp -d "${TMPDIR:-/tmp}/proofs-bridge.XXXXXXXX")
trap 'rm -rf -- "$work"' EXIT
mode=()
case $* in
    '') ;;
    --quick) mode=(--quick) ;;
    *) echo "Usage: $0 [--quick]" >&2; exit 2 ;;
esac
p=certificates/langlands-ramanujan
flags=(-std=c99 -O3 -pedantic-errors -Wall -Wextra -Werror -Wconversion -Wsign-conversion -Wshadow -Wundef)
if [[ ${SANITIZE:-0} == 1 ]]; then
    flags+=(-fsanitize=undefined -fno-sanitize-recover=all)
fi
cc=("${CC:-cc}" "${flags[@]}")
"${cc[@]}" -c "$p/c99/langlands_bridge_scalar.c" -o "$work/scalar.o"
"${cc[@]}" -c "$p/c99/langlands_bridge_cert.c" -o "$work/check.o"
if "${cc[@]}" "$work/check.o" -o "$work/not-linked" 2> "$work/link.err"; then
    echo 'Unexpectedly built the certificate without the two transitions' >&2
    exit 1
fi
for name in l_Bridge_Packet_step l_Bridge_UnitProduct_step; do grep -Fq "$name" "$work/link.err"; done
"${cc[@]}" "$work/check.o" "$work/scalar.o" -o "$work/plain"
"${RUSTC:-rustc}" --edition 2021 --crate-type=lib -C opt-level=3 -C panic=abort \
    --emit=obj -D warnings "$p/rust/langlands_bridge.rs" -o "$work/mirror.o"

# Both Rust entry points already have the C calling convention. Bind their
# object names at compile time. No attributes or source changes are needed.
nm -g "$work/mirror.o" > "$work/symbols"
entry() {
    local symbol
    symbol=$(awk -v name="$1" '$(NF-1)=="T" && index($NF,name)>0 {print $NF}' "$work/symbols")
    [[ $symbol =~ ^[A-Za-z_][A-Za-z_0-9]*$ ]] || exit 1
    if [[ $(uname -s) == Darwin ]]; then symbol=${symbol#_}; fi
    printf '%s\n' "$symbol"
}
packet=$(entry packet_step)
unit=$(entry unit_product_step)
"${cc[@]}" -DBRIDGE_COMPARE_RUST "-Dparity_packet=$packet" "-Dparity_unit=$unit" \
    "$p/c99/langlands_bridge_cert.c" "$work/scalar.o" "$work/mirror.o" -o "$work/compare"
cd "$work"
./compare "${mode[@]}" > summary
grep -Fq '"pass":true' summary
grep -Fq '"rust_compared":true' summary
cat summary

expect_code() {
    local wanted=$1 actual=0
    shift
    "$@" > result 2> diagnostic || actual=$?
    [[ $actual == "$wanted" ]]
}
for driver in ./plain ./compare; do
    expect_code 0 "$driver" --cell 0 5 1 1 0 2
    grep -Fxq '{"digits_in_range":true,"word":"0x8002000000050501","negative":true}' result
    expect_code 1 "$driver" --cell 18446744073709551615 256 0 0 0 0
    grep -Fxq '{"digits_in_range":false,"word":"0x8000000000000000","negative":true}' result
    expect_code 2 "$driver" --cell 18446744073709551616 1 0 0 0 0
    expect_code 2 "$driver" --cell -1 1 0 0 0 0
    expect_code 2 "$driver" --orbit 4294967296 0 </dev/null
    expect_code 2 "$driver" --orbit 1 1 </dev/null
    expect_code 0 "$driver" --orbit 1 0 <<<'0 0 0 0 0'
    grep -Fxq '{"accepted":true,"rows":1,"residue":0}' result
    expect_code 0 "$driver" --orbit 5 1 <<<'2 3 2 0 2
3 2 2 1 1'
    grep -Fxq '{"accepted":true,"rows":2,"residue":1}' result
    expect_code 1 "$driver" --orbit 5 1 <<<'2 3 2 0 2
3 2 2 1 4
1 1 1 0 4'
    grep -Fxq '{"accepted":false,"rows":3,"first_bad_row":2}' result
    expect_code 2 "$driver" --orbit 5 1 <<<'2 3 2 0 2 0'
    expect_code 2 "$driver" --orbit 5 1 <<<'2 3 2 0'
    expect_code 2 "$driver" --orbit 5 1 <<<'2 3 2 0 -2'
done
printf 'Both transitions, reversed sign, witnesses, rejection and parsing passed.\n'
