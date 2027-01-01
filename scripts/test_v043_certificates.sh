#!/usr/bin/env bash
# SPDX-License-Identifier: MIT
# Copyright (c) 2027 Natsuki Yamaguchi | https://copull.ai | https://github.com/copull-ai/proofs
set -euo pipefail
export LC_ALL=C
umask 077
cd "$(dirname "$0")/.."
work=$(mktemp -d "${TMPDIR:-/tmp}/proofs-v043.XXXXXXXX")
work=$(cd "$work" && pwd -P)
trap 'rm -rf -- "$work"' EXIT
cc=${CC:-cc}
strict=(-std=c99 -pedantic-errors -Wall -Wextra -Werror -Wconversion -Wsign-conversion -Wshadow -Wundef)
san=(-O1 -g -fsanitize=undefined -fno-sanitize-recover=all)

for dir in decoder-endpoint-capacity qldpc-parity qldpc-strip-routes; do
    (cd "certificates/$dir" && sha256sum --strict --check --quiet SHA256SUMS)
done

for mode in opt san; do
    if [[ $mode == opt ]]; then flags=("${strict[@]}" -O2); else flags=("${strict[@]}" "${san[@]}"); fi

    "$cc" "${flags[@]}" \
        certificates/decoder-endpoint-capacity/c99/decoder_endpoint_capacity_cert.c \
        certificates/decoder-endpoint-capacity/c99/decoder_endpoint_capacity_scalar.c -o "$work/dec_ep"
    "$work/dec_ep" test > "$work/ep_test.txt"
    cmp certificates/decoder-endpoint-capacity/receipts/test.txt "$work/ep_test.txt"
    "$work/dec_ep" < certificates/decoder-endpoint-capacity/examples/limits.txt > "$work/ep_limits.txt"
    cmp certificates/decoder-endpoint-capacity/receipts/limits.txt "$work/ep_limits.txt"
    "$work/dec_ep" < certificates/decoder-endpoint-capacity/examples/observations.txt > "$work/ep_obs.txt"
    cmp certificates/decoder-endpoint-capacity/receipts/examples.txt "$work/ep_obs.txt"

    "$cc" "${flags[@]}" \
        certificates/qldpc-parity/c99/parity_cert.c \
        certificates/qldpc-parity/c99/parity_scalar.c -o "$work/par_cert"
    "$work/par_cert" > "$work/par_cert.txt"
    "$cc" "${flags[@]}" \
        certificates/qldpc-parity/c99/parity_groups.c \
        certificates/qldpc-parity/c99/parity_scalar.c -o "$work/par_groups"
    "$work/par_groups" > "$work/par_groups.txt"
    "$cc" "${flags[@]}" \
        certificates/qldpc-parity/c99/parity_grid.c \
        certificates/qldpc-parity/c99/parity_scalar.c -o "$work/par_grid"
    "$work/par_grid" > "$work/par_grid.txt"

    "$cc" "${flags[@]}" \
        certificates/qldpc-strip-routes/c99/routes_cert.c \
        certificates/qldpc-strip-routes/c99/routes_scalar.c -o "$work/routes_cert"
    "$work/routes_cert" > "$work/routes_cert.txt"
    "$cc" "${flags[@]}" certificates/qldpc-strip-routes/c99/crossings.c -o "$work/crossings"
    "$cc" "${flags[@]}" certificates/qldpc-strip-routes/c99/span.c -o "$work/span"
    "$cc" "${flags[@]}" certificates/qldpc-strip-routes/c99/strip_structure.c -o "$work/strip_structure"
done
echo "ok  v0.43 decoder endpoint capacity retention bounds, weight-four planar CSS parity bounds and two-strip tagged-cycle routes"
