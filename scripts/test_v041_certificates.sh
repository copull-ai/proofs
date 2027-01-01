#!/usr/bin/env bash
# SPDX-License-Identifier: MIT
# Copyright (c) 2027 Natsuki Yamaguchi | https://copull.ai | https://github.com/copull-ai/proofs
set -euo pipefail
export LC_ALL=C
umask 077
cd "$(dirname "$0")/.."
work=$(mktemp -d "${TMPDIR:-/tmp}/proofs-v041.XXXXXXXX")
work=$(cd "$work" && pwd -P)
trap 'rm -rf -- "$work"' EXIT
cc=${CC:-cc}
strict=(-std=c99 -pedantic-errors -Wall -Wextra -Werror -Wconversion -Wsign-conversion -Wshadow -Wundef)
san=(-O1 -g -fsanitize=undefined -fno-sanitize-recover=all)

for mode in opt san; do
    if [[ $mode == opt ]]; then flags=("${strict[@]}" -O2); else flags=("${strict[@]}" "${san[@]}"); fi

    "$cc" "${flags[@]}" -DCHECK_SCALAR \
        certificates/gln-ramanujan-selberg-witnesses/c99/ramanujan_selberg_cert.c \
        certificates/gln-ramanujan-selberg-witnesses/c99/ramanujan_selberg_scalar.c -o "$work/rs_cert"
    "$work/rs_cert" --self-test > "$work/rs.out"
    "$work/rs_cert" --table > "$work/delta.tsv"
    cmp certificates/gln-ramanujan-selberg-witnesses/data/delta.tsv "$work/delta.tsv"

    "$cc" "${flags[@]}" -DCHECK_SCALAR \
        certificates/gln-hecke-landau-radical/c99/hecke_landau_cert.c \
        certificates/gln-hecke-landau-radical/c99/hecke_landau_scalar.c -o "$work/hl_cert"
    "$work/hl_cert" --self-test > "$work/hl.out"
    "$work/hl_cert" --table > "$work/cyclic.tsv"
    cmp certificates/gln-hecke-landau-radical/data/cyclic.tsv "$work/cyclic.tsv"

    "$cc" "${flags[@]}" -DCHECK_SCALAR \
        certificates/stabilizer-renyi-rank3-floor/c99/renyi_floor_cert.c \
        certificates/stabilizer-renyi-rank3-floor/c99/renyi_floor_scalar.c -o "$work/renyi_cert"
    "$work/renyi_cert" --report > "$work/moments.txt"
    cmp certificates/stabilizer-renyi-rank3-floor/receipts/moments.txt "$work/moments.txt"

    "$cc" "${flags[@]}" -DCHECK_SCALAR \
        certificates/stabilizer-short-shells/c99/walsh_shells_cert.c \
        certificates/stabilizer-short-shells/c99/walsh_shells_scalar.c -o "$work/walsh_cert"
    "$work/walsh_cert" --report > "$work/walsh.txt"
    cmp certificates/stabilizer-short-shells/receipts/walsh.txt "$work/walsh.txt"

    "$cc" "${flags[@]}" -DCHECK_SCALAR \
        certificates/stabilizer-four-lines/c99/four_lines_cert.c \
        certificates/stabilizer-four-lines/c99/four_lines_scalar.c -o "$work/four_cert"
    "$work/four_cert" --report > "$work/four.txt"
    cmp certificates/stabilizer-four-lines/receipts/checks.txt "$work/four.txt"

    "$cc" "${flags[@]}" -DCHECK_SCALAR \
        certificates/stabilizer-inverse-cost/c99/inverse_cost_cert.c \
        certificates/stabilizer-inverse-cost/c99/inverse_cost_scalar.c -o "$work/inv_cert"
    "$work/inv_cert" --report > "$work/inv.txt"
    cmp certificates/stabilizer-inverse-cost/receipts/checks.txt "$work/inv.txt"
    "$cc" "${flags[@]}" \
        certificates/stabilizer-inverse-cost/c99/stream_cert.c -o "$work/inv_stream"
    "$work/inv_stream" --report > "$work/stream.txt"
    cmp certificates/stabilizer-inverse-cost/receipts/stream.txt "$work/stream.txt"

    "$cc" "${flags[@]}" \
        certificates/qldpc-coset-realtime-decoder/c99/qldpc_coset_realtime_decoder_cert.c -lm -o "$work/dec_cert"
    for cf in certificates/qldpc-coset-realtime-decoder/examples/*.case; do
        "$work/dec_cert" "${cf%.case}.dat" "$cf" > /dev/null
    done
    "$cc" "${flags[@]}" \
        certificates/qldpc-coset-realtime-decoder/c99/vote_tests.c \
        certificates/qldpc-coset-realtime-decoder/c99/qldpc_coset_realtime_scalar.c -o "$work/vote_tests"
    "$work/vote_tests" > "$work/vote.out"
    "$cc" "${flags[@]}" certificates/qldpc-coset-realtime-decoder/c99/readout_bound.c -o "$work/readout"
    "$cc" "${flags[@]}" certificates/qldpc-coset-realtime-decoder/c99/syndrome_census.c -o "$work/census"

    "$cc" "${flags[@]}" \
        certificates/magic-state-stabilizer-rank/c99/magic_state_stabilizer_rank_cert.c -o "$work/magic_cert"
    "$work/magic_cert" > "$work/magic.log"
    cmp certificates/magic-state-stabilizer-rank/receipts/exact.log "$work/magic.log"
    "$cc" "${flags[@]}" \
        certificates/magic-state-stabilizer-rank/c99/test_scalar.c \
        certificates/magic-state-stabilizer-rank/c99/magic_state_stabilizer_rank_scalar.c -o "$work/magic_test"
    "$work/magic_test" > "$work/magic_scalar.log"
    cmp certificates/magic-state-stabilizer-rank/receipts/scalar-test.log "$work/magic_scalar.log"
done
echo "ok  v0.41 automorphic witnesses, stabilizer moment floors, coset likelihood decisions and magic-state stabilizer rank"
