#!/bin/sh
# SPDX-License-Identifier: MIT
set -eu
umask 077
export LC_ALL=C
cd "$(dirname "$0")"
out=$(mktemp -d "${TMPDIR:-/tmp}/columns.XXXXXXXX")
echo "Replay directory $out"
cc99() {
    if [ "${SANITIZE:-0}" = 1 ]; then set -- -fsanitize=undefined -fno-sanitize-recover=all "$@"; fi
    "${CC:-cc}" -std=c99 -O2 -Wall -Wextra -pedantic-errors -Werror -Wconversion -Wsign-conversion "$@"
}
checkrup() {
    gzip -dc "$2" > "$out/check.rup"
    "$out/rup" proof "$1" "$out/check.rup"
}
cc99 circuits/src/net.c circuits/src/majority.c circuits/src/compare.c -o "$out/cmp"
cc99 circuits/src/rup.c -o "$out/rup"
cc99 arithmetic/product_cert.c -o "$out/product"
for spec in 'square 64' 'multiplier 128' 'hyp 256'; do
    (
    set -- $spec
    cd "arithmetic/$1"
    "$out/product" "$2"
    case "$1" in
      square)
        cc99 net.c square_graph.c polynomial.c balance.c -o "$out/reference"
        "$out/reference" reference.blif witness.txt "$out/test.cnf"
        checkrup "$out/test.cnf" exceptions.rup.gz;;
      multiplier)
        cc99 net.c bind.c balance.c cofactor.c -o "$out/reference"
        "$out/reference" reference.blif identities.txt "$out/test.cnf"
        checkrup "$out/test.cnf" exceptions.rup.gz;;
      hyp)
        cc99 net.c bind.c balance.c split.c -o "$out/reference"
        "$out/reference" reference.blif identities.txt "$out/left.cnf" "$out/right.cnf" "$out/root.blif"
        checkrup "$out/left.cnf" left.rup.gz
        checkrup "$out/right.cnf" right.rup.gz
        "$out/cmp" mig "$out/root.blif" s128.v "$out/test.cnf"
        checkrup "$out/test.cnf" root.rup.gz;;
    esac
    )
done
for opt in size depth;do
    "$out/cmp" blif circuits/mem_ctrl/reference.blif "memory/$opt/network.blif" "$out/test.cnf"
    checkrup "$out/test.cnf" "memory/$opt/proof.rup.gz"
done
cc99 sine/net.c sine/planes_cert.c -o "$out/sin"
"$out/sin" circuits/sin/reference.blif sine/network.blif
case "${1:-all}" in
  all|short) sh circuits/replay.sh "${1:-all}";;
  supplement) echo "Completed arithmetic and LUT checks";;
  *) exit 2;;
esac
