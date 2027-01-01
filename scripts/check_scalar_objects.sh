#!/usr/bin/env bash
# SPDX-License-Identifier: MIT
# Copyright (c) 2026 Natsuki Yamaguchi | https://copull.ai | https://github.com/copull-ai/proofs
# Linux ELF check for the freestanding part of each new certificate.
set -euo pipefail
export LC_ALL=C
umask 077
cd "$(dirname "$0")/.."
if [[ $# == 0 ]]; then
    work=$(mktemp -d "${TMPDIR:-/tmp}/proofs-objects.XXXXXXXX")
    trap 'rm -rf -- "$work"' EXIT
elif [[ $# == 2 && $1 == --out ]]; then
    mkdir -- "$2"
    work=$(cd "$2" && pwd -P)
else
    echo 'Usage: check_scalar_objects.sh [--out NEW_DIRECTORY]' >&2
    exit 2
fi
cc=${CC:-cc}
inspect() {
    local tag=$1 obj=$2
    nm -u "$obj" > "$obj.undefined"
    test ! -s "$obj.undefined"
    nm --defined-only -g "$obj" > "$obj.symbols"
    size -A -d "$obj" > "$obj.sections"
    # Sum all nonempty executable text, including split function sections.
    # Reject writable sections even when their names are unconventional.
    awk '$1 ~ /^\.text($|\.)/ {code+=$2}
         $1 ~ /^\.(data|bss|sdata|sbss|tdata|tbss)($|\.)/ {rw+=$2}
         END {exit !(rw==0 && code>0)}' "$obj.sections"
    readelf --wide --section-headers "$obj" > "$obj.elf"
    awk '/^ *\[[ 0-9]+\]/ {
             sub(/^ *\[[ 0-9]+\] +/,"")
             if ($7 ~ /W/ && $5 !~ /^0+$/) bad=1
         }
         END {exit bad}' "$obj.elf"
    if nm "$obj" | grep -E ' [BbCcDdGgSs] | (malloc|calloc|realloc|free|alloca)$' > "$obj.unexpected"; then
        echo "Unexpected writable symbol or allocation reference in $tag" >&2
        exit 1
    fi
    local bytes
    bytes=$(awk '$1 ~ /^\.text($|\.)/ {code+=$2} END {print code}' "$obj.sections")
    printf '%s\t%s\t0\t0\t0\t0\n' "$tag" "$bytes"
}

printf 'name\ttext_bytes\tdata_bytes\tbss_bytes\tallocator_refs\tundefined\n'
embedded=(
    certificates/spin-exchange/spin_cert.c
    certificates/block-encoding/c99/block_shift_cert.c
    certificates/lattice-cohomology/c99/lattice_cohomology_cert.c
    certificates/fermion-hopping/c99/fermion_hopping_cert.c
    certificates/quantum-kernels/c99/quantum_kernels_cert.c
    certificates/reflected-factors/c99/reflected_factors_cert.c
    certificates/molecular-block-encoding/c99/molecular_block_cert.c
    certificates/heavyweight-quantum/c99/heavyweight_quantum_cert.c
    certificates/kagome-nmr/c99/kagome_nmr_cert.c
)
separate=(
    certificates/gaussian-positivity/c99/gaussian_kernel_scalar.c
    certificates/langlands-ramanujan/c99/langlands_bridge_scalar.c
    certificates/ndjson-slicer/c99/export_cone_slicer_kernel.c
    certificates/qldpc-bounds/c99/qldpc_bounds_scalar.c
    certificates/qldpc-square-cover/c99/square_cover_scalar.c
    certificates/qldpc-bilayer/c99/bilayer_scalar.c
    certificates/qldpc-unrestricted/c99/unrestricted_parity_scalar.c
    certificates/ftqc-fullstack-system/c99/ftqc_fullstack_scalar.c
    certificates/heighted-place-marks/c99/heighted_place_mark_scalar.c
    certificates/gln-rh-spine/c99/mellin_residue_scalar.c
    certificates/qldpc-tilted-torus/c99/tilted_scalar.c
    certificates/qldpc-folded-ribbon/c99/ribbon_scalar.c
    certificates/qldpc-bilayer-plates/c99/plates_scalar.c
    certificates/qldpc-paired-presentations/c99/paired_presentations_scalar.c
    certificates/gln-ramanujan-selberg-witnesses/c99/ramanujan_selberg_scalar.c
    certificates/gln-hecke-landau-radical/c99/hecke_landau_scalar.c
    certificates/stabilizer-renyi-rank3-floor/c99/renyi_floor_scalar.c
    certificates/stabilizer-short-shells/c99/walsh_shells_scalar.c
    certificates/stabilizer-four-lines/c99/four_lines_scalar.c
    certificates/stabilizer-inverse-cost/c99/inverse_cost_scalar.c
    certificates/qldpc-coset-realtime-decoder/c99/qldpc_coset_realtime_scalar.c
    certificates/magic-state-stabilizer-rank/c99/magic_state_stabilizer_rank_scalar.c
    certificates/qae-chebyshev-fisher-lower-bound/c99/qae_chebyshev_fisher_scalar.c
    certificates/decoder-endpoint-capacity/c99/decoder_endpoint_capacity_scalar.c
    certificates/qldpc-parity/c99/parity_scalar.c
    certificates/qldpc-strip-routes/c99/routes_scalar.c
)
for source in "${embedded[@]}" "${separate[@]}"; do
    tag=$(basename "$source" .c)
    obj="$work/$tag.o"
    input=$source
    if [[ $source == *_cert.c ]]; then
        # Export the embedded definitions for inspection. Only the linkage
        # macro changes. The compiler must emit the body even if unused here.
        input="$work/$tag.c"
        awk '/^#define LEAN_EXPORT static inline$/ {print "#define LEAN_EXPORT"; ++marks; next}
             {print}
             /^#undef LEAN_EXPORT$/ {++ends; exit}
             END {if (marks!=1 || ends!=1) exit 1}' "$source" > "$input"
    fi
    "$cc" -std=c99 -O2 -ffreestanding -fno-builtin -pedantic-errors -Wall -Wextra -Werror \
        -c "$input" -o "$obj"
    awk '/^(LEAN_EXPORT |COPULL_Q_l_).*[{]$/ {sub(/\(.*/,""); print $NF}' "$input" \
        | sort > "$obj.expected"
    test -s "$obj.expected"
    inspect "$tag" "$obj"
    awk '$2=="T" {print $3}' "$obj.symbols" | sort > "$obj.actual"
    cmp "$obj.expected" "$obj.actual"
done

# Inspect the two independent implementations as standalone objects.
# The programs that parse input or print reports are outside this check.
for unit in certificates/langlands-ramanujan/rust/langlands_bridge.rs \
            certificates/ndjson-slicer/rust/export_cone_slicer.rs; do
    tag=$(basename "$unit" .rs)_rust
    obj="$work/$tag.o"
    grep -Fxq '#![no_std]' "$unit"
    grep -Fxq '#![forbid(unsafe_code)]' "$unit"
    "${RUSTC:-rustc}" --edition 2021 --crate-type=lib -C opt-level=3 -C panic=abort \
        --emit=obj -D warnings "$unit" -o "$obj"
    inspect "$tag" "$obj"
    case $tag in
        langlands_bridge_rust) codes=(packet_step unit_product_step) ;;
        export_cone_slicer_rust) codes=(export_cone_step_kernel) ;;
        *) exit 2 ;;
    esac
    for name in "${codes[@]}"; do grep -Fq "$name" "$obj.symbols"; done
done
