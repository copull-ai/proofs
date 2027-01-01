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
if (( $# == 0 )) || [[ $# == 2 && $1 == --jobs ]]; then
    if (( $# == 2 )); then
        jobs=$2
        [[ $jobs =~ ^([1-9]|[1-5][0-9]|6[0-4])$ ]] || { echo 'Expected --jobs 1..64' >&2; exit 2; }
        # Budget 16 GiB per concurrent certificate replay. Fall back to serial.
        limit=$(awk '/^MemAvailable:/ {print int($2 / 16777216); exit}' /proc/meminfo 2>/dev/null || true)
        [[ $limit =~ ^[1-9][0-9]*$ ]] || limit=1
        if (( jobs > limit )); then set -- --jobs "$limit"; fi
    fi
    set -- "$@" --strict-lexical --elegance certificates/hadamard certificates/autocorrelation \
        certificates/dense-polynomial certificates/erdos-overlap certificates/sign-uncertainty \
        certificates/rocket-landing certificates/epfl certificates/degree-sensitivity \
        certificates/lieb-oxford certificates/sum-product certificates/class-group \
        certificates/reciprocal-fourier certificates/sunflower-capacity \
        certificates/euler-hasse-selmer certificates/epfl-mig \
        certificates/spin-exchange certificates/block-encoding \
        certificates/lattice-cohomology certificates/fermion-hopping \
        certificates/quantum-kernels certificates/molecular-block-encoding \
        certificates/reflected-factors certificates/heavyweight-quantum \
        certificates/kagome-nmr certificates/gaussian-positivity \
        certificates/langlands-ramanujan certificates/ndjson-slicer \
        certificates/qldpc-bounds certificates/qldpc-square-cover \
        certificates/qldpc-bilayer certificates/qldpc-unrestricted \
        certificates/ftqc-fullstack-system certificates/heighted-place-marks \
        certificates/gln-rh-spine \
        certificates/qldpc-tilted-torus certificates/qldpc-folded-ribbon \
        certificates/qldpc-bilayer-plates certificates/qldpc-paired-presentations \
        certificates/gln-ramanujan-selberg-witnesses certificates/gln-hecke-landau-radical \
        certificates/stabilizer-renyi-rank3-floor certificates/stabilizer-short-shells \
        certificates/stabilizer-four-lines certificates/stabilizer-inverse-cost \
        certificates/qldpc-coset-realtime-decoder certificates/magic-state-stabilizer-rank \
        certificates/qae-chebyshev-fisher-lower-bound \
        certificates/decoder-endpoint-capacity certificates/qldpc-parity \
        certificates/qldpc-strip-routes
fi
case " $* " in
    *" --jobs "*|*" -j "*) "$work/verify" --nanoda "$@" | LC_ALL=C sort ;;
    *) "$work/verify" --nanoda "$@" ;;
esac
