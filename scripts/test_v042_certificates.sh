#!/usr/bin/env bash
# SPDX-License-Identifier: MIT
# Copyright (c) 2027 Natsuki Yamaguchi | https://copull.ai | https://github.com/copull-ai/proofs
set -euo pipefail
export LC_ALL=C
umask 077
cd "$(dirname "$0")/.."
work=$(mktemp -d "${TMPDIR:-/tmp}/proofs-v042.XXXXXXXX")
work=$(cd "$work" && pwd -P)
trap 'rm -rf -- "$work"' EXIT
cc=${CC:-cc}
strict=(-std=c99 -pedantic-errors -Wall -Wextra -Werror -Wconversion -Wsign-conversion -Wshadow -Wundef)
san=(-O1 -g -fsanitize=undefined -fno-sanitize-recover=all)

(cd certificates/qae-chebyshev-fisher-lower-bound && sha256sum --strict --check --quiet SHA256SUMS)

for mode in opt san; do
    if [[ $mode == opt ]]; then flags=("${strict[@]}" -O2); else flags=("${strict[@]}" "${san[@]}"); fi

    "$cc" "${flags[@]}"         certificates/qae-chebyshev-fisher-lower-bound/c99/qae_chebyshev_fisher_cert.c         certificates/qae-chebyshev-fisher-lower-bound/c99/qae_chebyshev_fisher_scalar.c -o "$work/qae_cert"
    (cd certificates/qae-chebyshev-fisher-lower-bound && "$work/qae_cert" > "$work/examples.txt" && cmp receipts/examples.txt "$work/examples.txt")
    (cd certificates/qae-chebyshev-fisher-lower-bound && "$work/qae_cert" --risk > "$work/risk.tsv" && cmp receipts/risk.tsv "$work/risk.tsv")

    "$cc" "${flags[@]}"         certificates/qae-chebyshev-fisher-lower-bound/c99/stamp_tests.c         certificates/qae-chebyshev-fisher-lower-bound/c99/qae_chebyshev_fisher_scalar.c -o "$work/qae_stamp"
    "$work/qae_stamp" > "$work/stamp.txt"
    cmp certificates/qae-chebyshev-fisher-lower-bound/receipts/stamp.txt "$work/stamp.txt"

    "$cc" "${flags[@]}"         certificates/qae-chebyshev-fisher-lower-bound/c99/finite_checks.c -o "$work/qae_finite"
    "$work/qae_finite" > "$work/finite.txt"
    cmp certificates/qae-chebyshev-fisher-lower-bound/receipts/finite.txt "$work/finite.txt"

    make -C certificates/qae-chebyshev-fisher-lower-bound negative OUT="$work/neg_$mode" READER="$work/qae_cert" > /dev/null
done
echo "ok  v0.42 quantum amplitude estimation Chebyshev-Fisher and Ziv-Zakai lower bounds"
