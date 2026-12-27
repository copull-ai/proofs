#!/usr/bin/env bash
# SPDX-License-Identifier: MIT
# Copyright (c) 2026 Natsuki Yamaguchi | https://copull.ai
# Cross-check the arithmetic and verify that damaged inputs fail for the expected reasons.
set -euo pipefail
cd "$(dirname "$0")/../certificates/autocorrelation"
export LC_ALL=C
work=$(mktemp -d "${TMPDIR:-/tmp}/acorr.XXXXXXXX")
trap 'rm -rf -- "$work"' EXIT
cc -std=c99 -pedantic-errors -Wall -Wextra -Werror -Wconversion -Wsign-conversion \
    -O2 acorr_check.c -o "$work/check"
"$work/check" witness.json
"$work/check" witness.json --strengthened
"$work/check" witness.json --leads > "$work/leads"
cc -std=c99 -pedantic-errors -O2 -Wall -Wextra -Werror -Wconversion -Wsign-conversion \
    verify_1c_bernstein_and_smoothing.c -o "$work/bernstein"
"$work/bernstein" --self-test --compare-leads "$work/leads" --check-complete > "$work/strict"
cat "$work/strict"
cc -std=c99 -pedantic-errors -Wall -Wextra -Werror -O1 -g \
    -fsanitize=undefined -fno-sanitize-recover=all verify_1c_bernstein_and_smoothing.c -o "$work/bernstein-ubsan"
"$work/bernstein-ubsan" --self-test --compare-leads "$work/leads" --check-complete > "$work/ubsan"
cmp "$work/strict" "$work/ubsan"
# The exact replay binds both sources and both tables to the same fixed data.
mkdir -p "$work/proof"
cp proof/*.lean "$work/proof/"
cp complete-input.txt witness.json "$work/"
(
    cd "$work"
    ./bernstein --compare-leads leads > /dev/null
    for target in witness.json complete-input.txt leads proof/*.lean; do
        cp "$target" pristine
        printf '0\n' >> "$target"
        if ./bernstein --compare-leads leads > rejection 2>&1; then
            echo "Unexpected acceptance of modified $target" >&2
            exit 1
        fi
        mv pristine "$target"
    done
    ./bernstein --compare-leads leads > /dev/null
)
cc -std=c99 -pedantic-errors -Wall -Wextra -Werror -O1 -g \
    -fsanitize=undefined -fno-sanitize-recover=all acorr_check.c -o "$work/check-ubsan"
"$work/check-ubsan" witness.json --strengthened

reject() {
    local status=0
    "$work/check" "$work/damaged.json" > "$work/reason" 2>&1 || status=$?
    if [[ $status != "$1" ]] || ! grep -Fxq "$2" "$work/reason"; then
        cat "$work/reason" >&2
        echo "Expected refusal ($1) $2, got status $status" >&2
        exit 1
    fi
}
sed 's/"cnum": 4/"cnum": 5/' witness.json > "$work/damaged.json"
reject 3 "unexpected field value"
sed 's/"A": /"A": -/' witness.json > "$work/damaged.json"
reject 4 "ACORR_REFUSED shape"
sed 's/"pieces": \[\[0,/"pieces": [[1,/' witness.json > "$work/damaged.json"
reject 4 "ACORR_REFUSED shape"
sed 's/"A": [0-9]*/"A": 1/' witness.json > "$work/damaged.json"
reject 3 "nonpositive leading coefficient"
head -c 1024 witness.json > "$work/damaged.json"
reject 3 "short integer"
printf '%s\n' "$(cat witness.json)" '[]' > "$work/damaged.json"
reject 3 "trailing data or read failure"
echo "All six damaged input controls rejected"
