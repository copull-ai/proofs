#!/usr/bin/env bash
# SPDX-License-Identifier: MIT
# Copyright (c) 2026 Natsuki Yamaguchi | https://copull.ai | https://github.com/copull-ai/proofs
# Run from a checkout. All transient files go into a private directory.
set -euo pipefail
cd "$(dirname "$0")/.."
umask 077
work=$(mktemp -d "${TMPDIR:-/tmp}/proofs-replay.XXXXXXXX")
trap 'rm -rf -- "$work"' EXIT
work=$(cd "$work" && pwd -P)
export TMPDIR="$work"
lean_bin=$(lean --print-prefix)/bin
export PATH="$lean_bin:$PATH"
cc -std=c99 -D_XOPEN_SOURCE=700 -pedantic-errors -O2 -Wall -Wextra -Werror \
    scripts/verify_zero_axiom.c -o "$work/verify"
if (( $# == 0 )); then
    set -- --strict-lexical --elegance certificates/hadamard certificates/autocorrelation \
        certificates/dense-polynomial certificates/erdos-overlap certificates/sign-uncertainty \
        certificates/rocket-landing certificates/epfl certificates/degree-sensitivity \
        certificates/lieb-oxford certificates/sum-product certificates/class-group \
        certificates/reciprocal-fourier
fi
"$work/verify" --nanoda "$@"
