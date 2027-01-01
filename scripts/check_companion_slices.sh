#!/usr/bin/env bash
# SPDX-License-Identifier: MIT
# Copyright (c) 2026 Natsuki Yamaguchi | https://copull.ai | https://github.com/copull-ai/proofs
# Compare the four separately compiled word functions with fresh Lean output.
set -euo pipefail
export LC_ALL=C LEAN_NUM_THREADS=1 RAYON_NUM_THREADS=1
umask 077
cd "$(dirname "$0")/.."
if [[ $# == 0 ]]; then
    work=$(mktemp -d "${TMPDIR:-/tmp}/proofs-companions.XXXXXXXX")
    trap 'rm -rf -- "$work"' EXIT
elif [[ $# == 2 && $1 == --out ]]; then
    mkdir -- "$2"
    work=$(cd "$2" && pwd -P)
else
    echo 'Usage: check_companion_slices.sh [--out NEW_DIRECTORY]' >&2
    exit 2
fi
lean --version | grep -Fq '(version 4.36.0,'
cc -std=c99 -O2 -Wall -Wextra -Werror -pedantic-errors \
    scripts/slice_verbatim.c -o "$work/compare"
compare() {
    local folder=certificates/$1 name=$2 kernel=$3
    lean -j1 -DElab.async=false --root="$folder/proof" -o "$work/$name.olean" \
        -c "$work/$name.c" "$folder/proof/$name.lean"
    "$work/compare" "$folder/c99/$kernel.c" "$work/$name.c"
}
compare gaussian-positivity GaussianKernelPositivityCore gaussian_kernel_scalar
compare langlands-ramanujan LanglandsRamanujanShtukaBridge langlands_bridge_scalar
compare ndjson-slicer ExportConeSlicerCore export_cone_slicer_kernel
compare qldpc-bounds QldpcWeightFourAndBptBounds qldpc_bounds_scalar
compare qldpc-square-cover SquareCover square_cover_scalar
compare qldpc-bilayer BilayerCodeBounds bilayer_scalar
compare qldpc-unrestricted Code300 unrestricted_parity_scalar
compare ftqc-fullstack-system FtqcFullstackSystemCore ftqc_fullstack_scalar
compare heighted-place-marks HeightedPlaceMarkThresholdCore heighted_place_mark_scalar
compare gln-rh-spine MellinResidueClearanceCore mellin_residue_scalar
compare qldpc-tilted-torus Tilted tilted_scalar
compare qldpc-folded-ribbon Ribbon ribbon_scalar
compare qldpc-bilayer-plates Plates plates_scalar
compare qldpc-paired-presentations PairedPresentations paired_presentations_scalar
compare gln-ramanujan-selberg-witnesses RamanujanSelbergWitnesses ramanujan_selberg_scalar
compare gln-hecke-landau-radical HeckeLandauRadical hecke_landau_scalar
compare stabilizer-renyi-rank3-floor RenyiFloor renyi_floor_scalar
compare stabilizer-short-shells WalshShells walsh_shells_scalar
compare stabilizer-four-lines FourLines four_lines_scalar
compare stabilizer-inverse-cost InverseCost inverse_cost_scalar
compare qldpc-coset-realtime-decoder QldpcCosetRealtimeDecoder qldpc_coset_realtime_scalar
compare magic-state-stabilizer-rank MagicStateStabilizerRank magic_state_stabilizer_rank_scalar
compare qae-chebyshev-fisher-lower-bound QaeChebyshevFisherLowerBound qae_chebyshev_fisher_scalar
compare decoder-endpoint-capacity DecoderEndpointCapacity decoder_endpoint_capacity_scalar
compare qldpc-parity Parity parity_scalar
compare qldpc-strip-routes Routes routes_scalar

# A numerically identical but differently spelled limit changes the bytes.
# This checks that the comparison really uses the compiler's spelling.
p=certificates/ndjson-slicer/c99/export_cone_slicer_kernel.c
sed 's/1073741824ULL/0x40000000ULL/' "$p" > "$work/respelt.c"
if cmp -s "$p" "$work/respelt.c"; then
    echo 'Test constant missing' >&2
    exit 1
fi
rc=0
"$work/compare" "$work/respelt.c" "$work/ExportConeSlicerCore.c" > "$work/negative.log" 2>&1 || rc=$?
test "$rc" -eq 1
grep -Fq 'l_ConeReplay_exportConeStepKernel' "$work/negative.log"
echo 'ok  alternate spelling rejected'
