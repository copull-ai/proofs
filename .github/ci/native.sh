#!/usr/bin/env bash
# SPDX-License-Identifier: MIT
# Copyright (c) 2026 Natsuki Yamaguchi | https://copull.ai | https://github.com/copull-ai/proofs
# Run only the affected C99 programs, including their input data.
set -euo pipefail
export LC_ALL=C
: "${PLAN:?}"
out=$(mktemp -d "$PLAN/native.XXXXXXXX")
strict=(-std=c99 -pedantic-errors -Wall -Wextra -Werror)
san=(-O1 -g -fsanitize=undefined -fno-sanitize-recover=all)
run_program() {
    local src=$1
    shift
    cc "${strict[@]}" -Wconversion -Wsign-conversion -O2 "$src" -o "$out/check"
    "$out/check" "$@" < "$input" > "$out/normal"
    cc "${strict[@]}" "${san[@]}" "$src" -o "$out/check"
    "$out/check" "$@" < "$input" > "$out/sanitized"
    cmp "$out/normal" "$out/sanitized"
    cat "$out/normal"
}
while read -r target; do
    echo "=== $target ==="
    input=/dev/null
    case "$target" in
        industrial-classic/*|physics/*|selected/*)
            "$target/verify.sh"
            src=$PWD/$target/src
            units=("$src/test.c")
            for file in kernels oracle; do
                if [[ -f $src/$file.c ]]; then units+=("$src/$file.c"); fi
            done
            cc -std=c99 -D_XOPEN_SOURCE=700 -Wall -Wextra -Werror "${san[@]}" -I "$src" -I scripts \
                "${units[@]}" -o "$out/test"
            (export COPULL_EDITION_ROOT="$PWD/$target"; cd "$out"; ./test) ;;
        pure-math/c99/*_cert.c) run_program "$target" ;;
        autocorrelation)
            ./scripts/test_acorr.sh
            bash certificates/autocorrelation/test_complete.sh ;;
        dense-polynomial)
            input=certificates/dense-polynomial/instance.txt
            run_program certificates/dense-polynomial/check.c ;;
        hermite)
            run_program certificates/sign-uncertainty/SignUncertaintyHermiteFull_kernel.c \
                certificates/sign-uncertainty/proof/SignUncertaintyHermiteFull.lean ;;
        erdos-overlap)
            run_program certificates/erdos-overlap/overlap_check.c \
                certificates/erdos-overlap/proof/ErdosOverlapPure.lean ;;
        spline) ./scripts/test_sign_spline.sh ;;
        rocket-landing) ./scripts/test_rocket.sh ;;
        epfl)
            sh certificates/epfl/verify.sh
            sh certificates/epfl/verify.sh --ubsan ;;
        epfl-mig)
            sh certificates/epfl-mig/replay.sh short
            SANITIZE=1 sh certificates/epfl-mig/replay.sh short ;;
        block-encoding|lattice-cohomology|fermion-hopping|quantum-kernels|molecular-block-encoding|reflected-factors)
            (cd "certificates/$target" && sha256sum --strict --check --quiet SHA256SUMS)
            ./scripts/test_bounds.sh "$target" ;;
        quantum) ./scripts/test_quantum.sh ;;
        gaussian-positivity) ./scripts/test_gaussian.sh ;;
        langlands-ramanujan)
            ./scripts/test_bridge.sh
            SANITIZE=1 ./scripts/test_bridge.sh --quick ;;
        ndjson-slicer)
            if command -v zstd >/dev/null && pkg-config --exists libzstd; then
                ./scripts/test_cone.sh --zstd
            else
                ./scripts/test_cone.sh
            fi ;;
        qldpc-bounds|qldpc-square-cover|qldpc-bilayer|qldpc-unrestricted|ftqc-fullstack-system|heighted-place-marks|gln-rh-spine)
            ./scripts/test_v039_certificates.sh ;;
        qldpc-tilted-torus|qldpc-folded-ribbon|qldpc-bilayer-plates|qldpc-paired-presentations)
            ./scripts/test_v040_certificates.sh ;;
        gln-ramanujan-selberg-witnesses|gln-hecke-landau-radical|stabilizer-renyi-rank3-floor|stabilizer-short-shells|stabilizer-four-lines|stabilizer-inverse-cost|qldpc-coset-realtime-decoder|magic-state-stabilizer-rank)
            ./scripts/test_v041_certificates.sh ;;
        qae-chebyshev-fisher-lower-bound)
            ./scripts/test_v042_certificates.sh ;;
        decoder-endpoint-capacity|qldpc-parity|qldpc-strip-routes)
            ./scripts/test_v043_certificates.sh ;;
        *) ./scripts/test_bounds.sh "$target" ;;
    esac
done < "$PLAN/native"
