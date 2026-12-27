#!/bin/sh
# SPDX-License-Identifier: MIT
# Natsuki Yamaguchi, Copull, https://copull.ai
# https://github.com/copull-ai/proofs
set -eu
umask 077
export LC_ALL=C
full=0
san=off
for arg in "$@"; do
    case "$arg" in
        --ubsan) san=ubsan ;;
        --full) full=1 ;;
        *) echo "Usage  sh verify.sh [--ubsan] [--full]" >&2; exit 2 ;;
    esac
done
CC=${CC:-cc}
ABC=${ABC:-abc}
if [ "$full" = 1 ]; then
    ABC=$(command -v "$ABC") || { echo "Berkeley ABC required for --full" >&2; exit 2; }
    case "$ABC" in /*) ;; *) ABC=$PWD/$ABC ;; esac
fi
root=$(CDPATH= cd -P "$(dirname "$0")" && pwd)
cd "$root"
work=$(mktemp -d "${TMPDIR:-/tmp}/epfl.XXXXXXXX")
trap 'rm -rf -- "$work"' EXIT
trap 'exit 1' HUP INT TERM
export TMPDIR="$work"
test -z "$(find . -type l -print)"
test -z "$(find . ! -type f ! -type d -print)"
if command -v shasum >/dev/null 2>&1; then
    shasum -a 256 -c SHA256SUMS > "$work/hashes"
else
    sha256sum -c SHA256SUMS > "$work/hashes"
fi
find . -type f ! -path './SHA256SUMS' ! -path './receipts/originals.json' \
    ! -path './proof/scope.json' -print | sed 's@^\./@@' | sort > "$work/list"
cut -c 67- SHA256SUMS | sort > "$work/expected"
cmp "$work/expected" "$work/list"
echo 'PASS  verification input hashes and file list'

build() {
  if test "$san" = ubsan; then
    set -- -fsanitize=undefined -fno-sanitize-recover=all "$@"
  fi
  "$CC" -std=c99 -O2 -Wall -Wextra -Werror -pedantic-errors -Ireview "$@"
}
for spec in cavlc/cavlc decoder/corner residue/decoder voter/vote square/square lower/check; do
    key=$(dirname "$spec")
    unit=$(basename "$spec")
    dir=formal/$key
    build -ffreestanding -fno-builtin -c "$dir/$unit.c" -o "$work/$unit.o"
    case "$key" in
      lower|square) build "$dir/check.c" -o "$work/$key.test";;
      *) build "$dir/test.c" "$work/$unit.o" -o "$work/$key.test";;
    esac
    "$work/$key.test" > "$work/$key.out"
    printf 'PASS  %s  freestanding build and hosted checks\n' "$key"
done
test "$(wc -c < "$work/square.out" | tr -d ' ')" = 65536
build -c review/net.c -o "$work/net.o"
build "review/small.c" "$work/net.o" "$work/corner.o" "$work/cavlc.o" -o "$work/small"
build "review/isolation.c" -o "$work/isolation"
build review/compare.c "$work/net.o" -o "$work/compare"
build review/square.c "$work/net.o" "$work/square.o" -o "$work/patch"
build "review/mig.c" "review/voter.c" "review/schedule.c" "review/weights.c" review/miter.c \
    "$work/net.o" "$work/vote.o" -o "$work/voter"
build review/rup.c -o "$work/rup"
build review/square_graph.c review/polynomial.c review/balance.c "$work/net.o" -o "$work/balance"
build review/leaf_oracle.c -o "$work/leaf"
build review/karat.c "$work/net.o" -o "$work/karat"
build review/lower_bind.c "$work/net.o" -o "$work/lower"
build review/patch_bind.c "$work/net.o" -o "$work/cuts"

c=circuits/cavlc_size_2027.blif
s=circuits/square_size_2027.blif
v=circuits/voter.v
"$work/small" cavlc reference/epfl/cavlc.blif "$c" reference/upper/cavlc.blif
"$work/small" dec reference/epfl/dec.blif reference/dec258.blif reference/dec260.blif
lower() {
    "$work/lower" reference/epfl/ctrl.blif reference/epfl/dec.blif reference/epfl/cavlc.blif \
        reference/epfl/int2float.blif reference/epfl/i2c.blif reference/epfl/router.blif "$1"
}
lower formal/lower/adder_ripple.blif
set -- reference/pr157.blif "$s"
for i in 0 1 2 3 4 5 6; do
    prefix=proofs/square/patch/$i
    a=${prefix}_before.blif
    b=${prefix}_after.blif
    "$work/cuts" "$a" "$b" "$work/cut.cnf"
    cmp "$work/cut.cnf" "${prefix}_miter.cnf"
    set -- "$@" "$a" "$b"
done
"$work/patch" "$@"
"$work/balance" reference/epfl/square.blif proofs/square/aig/witness.txt "$work/unreachable.cnf"
cmp "$work/unreachable.cnf" proofs/square/aig/unreachable.cnf
"$work/karat" reference/pr103.blif proofs/square/unified/reference.blif review/leaf.h
if [ "$full" = 1 ]; then
    "$work/leaf"
else
    "$work/leaf" 65536
fi

while read -r tag left right size depth; do
    "$work/compare" "$left" "$right" "$size" "$depth" "$work/$tag.cnf" > "$work/$tag.metrics"
    cmp "$work/$tag.cnf" "proofs/lut6/$tag/problem.cnf"
    printf 'PASS  raw miter  %s  %s LUTs  %s levels\n' "$tag" "$size" "$depth"
done < proofs/lut6/list.txt
for tag in n7 n8; do
    "$work/isolation" "$tag" "$work/$tag.cnf"
    cmp "$work/$tag.cnf" "proofs/isolation/$tag/problem.cnf"
done
"$work/voter" "$v" blif reference/epfl/voter.blif review/blif.tree "$work/blif.cnf"
"$work/voter" "$v" blif reference/epfl/voter.blif review/blif.tree "$work/blifflip.cnf" flip
cmp "$work/blif.cnf" "proofs/voter/blif/problem.cnf"
cmp "$work/blifflip.cnf" "proofs/voter/blifflip/problem.cnf"

find proofs -type f -name '*.cnf' | sort > "$work/cnfs"
proofs=0
models=0
while IFS= read -r cnf; do
    case "$cnf" in
    */problem.cnf) proof=$(dirname "$cnf")/proof.lrat; model=$(dirname "$cnf")/model.txt;;
    *) proof=$(dirname "$cnf")/$(basename "$cnf" .cnf).lrat; model=$(dirname "$cnf")/$(basename "$cnf" .cnf).model;;
    esac
    printf '%s  ' "$cnf"
    if [ -s "$proof" ]; then
        test ! -f "$model"
        "$work/rup" proof "$cnf" "$proof"
        proofs=$((proofs+1))
    else
        test -s "$model"
        "$work/rup" model "$cnf" "$model"
        models=$((models+1))
    fi
done < "$work/cnfs"
test "$proofs" = 21 && test "$models" = 2 || exit 1
echo 'PASS  21 RUP refutations and 2 satisfying assignments'
reject() {
    reason=$1
    shift
    if "$@" > "$work/failure.log" 2>&1; then
        echo "Unexpected acceptance of $reason" >&2
        exit 1
    fi
    grep -F "$reason" "$work/failure.log" >/dev/null
}
awk '/^\.names/ && !x {print $0, "extra"; x=1; next} {print}' "$c" > "$work/over.blif"
reject 'invalid .names' "$work/small" cavlc reference/epfl/cavlc.blif "$work/over.blif"
awk '/^\.end/ {print ".names self self"; print "1 1"} {print}' "$c" > "$work/cycle.blif"
reject 'cycle' "$work/small" cavlc reference/epfl/cavlc.blif "$work/cycle.blif"
awk '/^\.end/ {print ".names spare"; print "1"} {print}' "$c" > "$work/dead.blif"
reject 'unused or non-LUT' "$work/small" cavlc reference/epfl/cavlc.blif "$work/dead.blif"
sed 's/assign y0 = n/assign y0 = ~n/' "$v" > "$work/inverted.v"
reject 'output polarity' "$work/voter" "$work/inverted.v"
printf '17985 0 0\n' > "$work/no-hints.lrat"
reject 'missing contradiction' "$work/rup" proof proofs/isolation/n8/problem.cnf "$work/no-hints.lrat"
printf 's SATISFIABLE\nv 1 0\n' > "$work/partial.model"
reject 'model size' "$work/rup" model proofs/isolation/n7/problem.cnf "$work/partial.model"
awk 'NR==1 {$1=3} {print}' proofs/square/aig/witness.txt > "$work/swapped.txt"
reject 'output equation' "$work/balance" reference/epfl/square.blif "$work/swapped.txt" "$work/no.cnf"
awk 'NR==18487 {$4=1-$4} {print}' proofs/square/aig/witness.txt > "$work/weight.txt"
reject 'residual support' "$work/balance" reference/epfl/square.blif "$work/weight.txt" "$work/no.cnf"
sed 's/n1002 = ( x0 /n1002 = ( ~x0 /;s/ | ( x0 \& x2 ) | ( x1 \& x2 )/ | ( ~x0 \& x2 ) | ( x1 \& x2 )/' "$v" > "$work/inverted_pin.v"
reject 'majority row' "$work/voter" "$work/inverted_pin.v"
awk 'NR==6 {$0="1"} {print}' formal/lower/adder_ripple.blif > "$work/carry.blif"
reject 'adder initial carry' lower "$work/carry.blif"
echo 'PASS  ten deliberate faults rejected'

if [ "$full" = 1 ]; then
    equivalence() {
        "$ABC" -s -c "cec -T 900 -n $1 $2" > "$work/comparison" 2>&1 || {
            cat "$work/comparison" >&2
            exit 1
        }
        cat "$work/comparison"
        grep -q '^Networks are equivalent\.' "$work/comparison" || {
            echo "Inconclusive or failed ABC comparison" >&2
            exit 1
        }
    }
    reference=proofs/square/unified/reference.blif
    equivalence reference/epfl/cavlc.blif "$c"
    equivalence reference/pr157.blif "$s"
    equivalence "$reference" "$s"
    equivalence "$reference" reference/pr103.blif
    echo 'PASS  full 32-bit block and four ABC comparisons'
else
    echo 'Run --full for the full 32-bit block and four ABC comparisons.'
fi
echo 'PASS  circuit checks complete'
