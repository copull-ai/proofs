#!/usr/bin/env bash
# SPDX-License-Identifier: MIT
# Copyright (c) 2026 Natsuki Yamaguchi | https://copull.ai | https://github.com/copull-ai/proofs
set -euo pipefail
export LC_ALL=C
umask 077
cd "$(dirname "$0")/.."
work=$(mktemp -d "${TMPDIR:-/tmp}/proofs-gaussian.XXXXXXXX")
work=$(cd "$work" && pwd -P)
trap 'rm -rf -- "$work"' EXIT
base=(-std=c99 -pedantic-errors -Wall -Wextra -Werror -Wconversion -Wsign-conversion -Wshadow -Wundef)
folder=certificates/gaussian-positivity
src=$folder/c99/gaussian_kernel
cc=${CC:-cc}
"$cc" "${base[@]}" -O2 -c "${src}_cert.c" -o "$work/check.o"
"$cc" "${base[@]}" -O2 -c "${src}_scalar.c" -o "$work/scalar.o"
if "$cc" "$work/check.o" -o "$work/absent" 2> "$work/link.err"; then
    echo 'checker linked without the generated object' >&2
    exit 1
fi
grep -Fq l_GaussianKernel_observe "$work/link.err"
"$cc" "$work/check.o" "$work/scalar.o" -o "$work/check"
"$work/check" > "$work/report"
cmp "$folder/receipts/check.json" "$work/report"
"$cc" "${base[@]}" -O1 -fsanitize=undefined -fno-sanitize-recover=all \
    "${src}_cert.c" "${src}_scalar.c" -o "$work/instrumented"
"$work/instrumented" > "$work/second"
cmp "$work/report" "$work/second"

step() {
    local value=$1 cap=$2
    shift 2
    local expected
    expected=$(printf '{"reading":%s,"at_or_above_limit":%s}' "$value" "$cap")
    test "$("$work/check" --step "$@")" = "$expected"
}
max=18446744073709551615
step 80 false 5 2 12 7
step 80 false 5 2 7 12
step 7 false 7 "$max" "$max" "$max"
step 4294836225 false 0 0 65535 0
step 4294967295 false 0 4294967294 0 1
step 4294967296 true 0 0 65536 0
step 4294967296 true 0 "$max" 0 1
step 4294967296 true 4294967295 0 0 1
step 4294967296 true 4294967296 0 0 0
step 4294967296 true "$max" 0 0 0
for bad in -1 +1 ' 1' '' 0x1 12x 18446744073709551616; do
    if "$work/check" --step 0 0 "$bad" 0 > "$work/invalid.out" 2> "$work/invalid.err"; then
        echo 'invalid input accepted' >&2
        exit 1
    fi
    grep -Fq 'unsigned decimal' "$work/invalid.err"
    test ! -s "$work/invalid.out"
done

# These clauses exclude single assignments. Count distinct signed literals
# in order, and check the energy criterion for every one of the 64 rows.
for moment in 3 1; do
    if [[ $moment == 3 ]]; then option=--cnf; else option=--control-cnf; fi
    "$work/check" "$option" > "$work/rows"
    awk -v m="$moment" '
    $1=="c" {next}
    $1=="p" {if (++headers != 1 || $2!="cnf" || $3!=6 || NF!=4) bad=1; total=$4; next}
    {
        if (NF!=7 || $7!=0) bad=1
        row=0
        for (i=1; i<=6; ++i) {
            if ($i!=i && $i!=-i) bad=1
            row+=($i<0)*2^(i-1)
        }
        if (++seen[row]!=1) bad=1
        ++count
    }
    END {
        for (r=0; r<64; ++r) {
            for (i=0; i<6; ++i) digit[i]=int(r/2^i)%2
            a=digit[0]-digit[1]; b=digit[2]-digit[3]; c=digit[4]-digit[5]
            keep=(a || b || c) && (a*a+b*b+2*a*c+m*c*c<=0)
            if ((seen[r]>0)==keep) bad=1
        }
        if (bad || headers!=1 || count!=total || count!=(m==3?64:60)) exit 1
    }' "$work/rows"
done

# Change a threshold only in a disposable copy. The compiled function
# should then disagree with the independent reference on an exact update.
sed 's/= 4294967296ULL;/= 4294967295ULL;/' "${src}_scalar.c" > "$work/short.c"
"$cc" "${base[@]}" -O2 "$work/check.o" "$work/short.c" -o "$work/changed"
if "$work/changed" --step 4294967295 0 1 0 > "$work/bad.out" 2> "$work/bad.err"; then
    echo 'changed limit was accepted' >&2
    exit 1
fi
grep -Fq 'requested step' "$work/bad.err"
echo 'ok  Gaussian matrices, linked word update, input boundaries and both six-bit searches'
