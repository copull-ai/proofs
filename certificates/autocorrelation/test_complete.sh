#!/usr/bin/env bash
# SPDX-License-Identifier: MIT
# Copyright (c) 2026 Natsuki Yamaguchi | https://copull.ai
# Replay the fixed input with the handwritten C program, then try damaged data.
set -euo pipefail
export LC_ALL=C
cd "$(dirname "$0")"
work=$(mktemp -d "${TMPDIR:-/tmp}/complete.XXXXXXXX")
trap 'rm -f -- "$work/check" "$work/sanitized" "$work/control" "$work/log" "$work/rows" "$work/bernstein"; rmdir -- "$work"' EXIT

cc -std=c99 -pedantic-errors -O2 -Wall -Wextra -Werror -Wconversion -Wsign-conversion \
    verify_1c_bernstein_and_smoothing.c -o "$work/bernstein"
"$work/bernstein" --check-complete
cc -std=c99 -pedantic-errors -Wall -Wextra -Werror -Wconversion -Wsign-conversion \
    -O2 acorr_complete_check.c -o "$work/check"
"$work/check" complete-input.txt | tee "$work/log"
grep -q '^ACORR_COMPLETE_ACCEPT lists=52 words=2706 pairs=171 ' "$work/log"
"$work/check" complete-input.txt -p > "$work/rows"
printf '%s  %s\n' 6de96e9bcab2818f327feaf9684717fe9805054e3856b78d74fa8b9fad8f98a2 \
    "$work/rows" | sha256sum --check --quiet
cc -std=c99 -pedantic-errors -Wall -Wextra -Werror -O1 -g \
    -fsanitize=undefined -fno-sanitize-recover=all acorr_complete_check.c -o "$work/sanitized"
"$work/sanitized" complete-input.txt > "$work/control"
cmp "$work/log" "$work/control"

reject() {
    local status=0
    "$work/check" "$work/control" > "$work/log" 2>&1 || status=$?
    if [[ $status != "$1" ]] || ! grep -Fq "$2" "$work/log"; then
        cat "$work/log" >&2
        echo "Expected status $1 and $2, got status $status" >&2
        exit 1
    fi
}

# The shape and mass checks happen before the polynomial tests.
head -n 2 complete-input.txt > "$work/control"
reject 3 "short input"
sed '3s/ / -/' complete-input.txt > "$work/control"
reject 4 "ACORR_COMPLETE_REFUSED shape"

# Increase the first exponent. Only the leading-word check should fail.
sed '73s/^11688 /11689 /' complete-input.txt > "$work/control"
reject 1 "exact_failures=0 word_failures=1 "

# Widen the tent while keeping the same lower estimate for the measure.
# This tests the final scalar comparison only.
sed '1s/ 80 79$/ 79 79/' complete-input.txt > "$work/control"
reject 1 "eps=10^-79 rho_positive=1 bound_improves=0"
grep -q '^ACORR_COMPLETE_REJECT .* exact_failures=0 word_failures=0 .* smoothing_failures=1$' "$work/log"
echo "All four complete-input controls rejected"
