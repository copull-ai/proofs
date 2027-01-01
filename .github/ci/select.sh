#!/usr/bin/env bash
# SPDX-License-Identifier: MIT
# Copyright (c) 2026 Natsuki Yamaguchi | https://copull.ai | https://github.com/copull-ai/proofs
# Select changed proof files, native tests and pairs of embedded definitions.
set -euo pipefail
export LC_ALL=C
: "${PLAN:?}"
for list in lean native pairs; do : > "$PLAN/$list"; done
declare -A changed=()
pure=0
while IFS= read -r -d '' path; do
    [[ -f $path ]] || continue
    case "$path" in
        pure-math/*|certificates/*|industrial-classic/*|physics/*|selected/*) ;;
        *) continue ;;
    esac
    case "$path" in *.md|*.license|*/SHA256SUMS) continue ;; esac
    [[ $path =~ ^[[:alnum:]_./@+-]+$ && ! -L $path ]] || exit 2
    changed[$path]=1
    if [[ $path == pure-math/* ]]; then pure=1; fi
    if [[ $path == *.lean ]]; then
        [[ $path == */proof/*.lean ]] || exit 2
        echo "$path" >> "$PLAN/lean"
    fi
    case "$path" in
        industrial-classic/*/*|physics/*/*|selected/*/*)
            IFS=/ read -r shelf edition rest <<< "$path"
            echo "$shelf/$edition" >> "$PLAN/native" ;;
        pure-math/c99/*_cert.c) echo "$path" >> "$PLAN/native" ;;
        pure-math/c99/*.c|pure-math/c99/*.h) echo "Missing test for $path" >&2; exit 2 ;;
        certificates/autocorrelation/*) echo autocorrelation >> "$PLAN/native" ;;
        certificates/epfl/*) echo epfl >> "$PLAN/native" ;;
        certificates/epfl-mig/*) echo epfl-mig >> "$PLAN/native" ;;
        certificates/block-encoding/*|certificates/lattice-cohomology/*|certificates/fermion-hopping/*|\
        certificates/quantum-kernels/*|certificates/molecular-block-encoding/*|certificates/reflected-factors/*)
            IFS=/ read -r shelf edition rest <<< "$path"
            echo "$edition" >> "$PLAN/native" ;;
        certificates/gaussian-positivity/*|certificates/langlands-ramanujan/*|certificates/ndjson-slicer/*|\
        certificates/qldpc-bounds/*|certificates/qldpc-square-cover/*|certificates/qldpc-bilayer/*|\
        certificates/qldpc-unrestricted/*|certificates/ftqc-fullstack-system/*|\
        certificates/heighted-place-marks/*|certificates/gln-rh-spine/*|\
        certificates/qldpc-tilted-torus/*|certificates/qldpc-folded-ribbon/*|\
        certificates/qldpc-bilayer-plates/*|certificates/qldpc-paired-presentations/*|\
        certificates/gln-ramanujan-selberg-witnesses/*|certificates/gln-hecke-landau-radical/*|\
        certificates/stabilizer-renyi-rank3-floor/*|certificates/stabilizer-short-shells/*|\
        certificates/stabilizer-four-lines/*|certificates/stabilizer-inverse-cost/*|\
        certificates/qldpc-coset-realtime-decoder/*|certificates/magic-state-stabilizer-rank/*|\
        certificates/qae-chebyshev-fisher-lower-bound/*|\
        certificates/decoder-endpoint-capacity/*|certificates/qldpc-parity/*|certificates/qldpc-strip-routes/*)
            IFS=/ read -r shelf edition rest <<< "$path"
            echo "$edition" >> "$PLAN/native" ;;
        certificates/heavyweight-quantum/*|certificates/kagome-nmr/*)
            echo quantum >> "$PLAN/native" ;;
        certificates/rocket-landing/*) echo rocket-landing >> "$PLAN/native" ;;
        certificates/sign-uncertainty/*Spline*.lean|certificates/sign-uncertainty/verify_93_spline_record.c)
            echo spline >> "$PLAN/native" ;;
        certificates/sign-uncertainty/*Hermite*.lean|certificates/sign-uncertainty/*_kernel.c)
            echo hermite >> "$PLAN/native" ;;
        certificates/*/*.lean|certificates/*/*.c|certificates/*/*.h|certificates/*/instance.txt|certificates/*/witness.txt)
            IFS=/ read -r shelf edition rest <<< "$path"
            if [[ $path != *.lean ]] || compgen -G "certificates/$edition/*.c" > /dev/null; then
                echo "$edition" >> "$PLAN/native"
            fi ;;
    esac
done < "$PLAN/changed"

# The pure mathematics receipt contains one row per embedded source.
if (( pure )); then
    jq -er '.slices[] | ["pure-math/"+.certifier, "pure-math/"+.lean_source, .embedded_sha256] | @tsv' \
        pure-math/receipts/c99_slices.json > "$PLAN/registry"
    while read -r c src digest; do
        [[ $c =~ ^pure-math/c99/[[:alnum:]_]+_cert\.c$ && $src =~ ^pure-math/proof/[[:alnum:]_]+\.lean$ ]]
        [[ $digest =~ ^[a-f0-9]{64}$ && -f $src && -f $c ]]
        if [[ -v changed[$src] || -v changed[$c] ]]; then
            echo "$c" >> "$PLAN/native"
            echo "$c $src $digest" >> "$PLAN/pairs"
        fi
    done < "$PLAN/registry"
    for c in "${!changed[@]}"; do
        if [[ $c == pure-math/c99/*_cert.c ]] && grep -q 'Unmodified Scalar Slice' "$c"; then
            grep -qF "$c " "$PLAN/pairs" || { echo "Missing source for $c" >&2; exit 2; }
        fi
    done
fi
while read -r dir source module; do
    src=certificates/$dir/proof/$module.lean
    c=certificates/$dir/$source.c
    host=$c
    case "$dir" in
        gaussian-positivity) host=certificates/$dir/c99/gaussian_kernel_cert.c ;;
        langlands-ramanujan) host=certificates/$dir/c99/langlands_bridge_cert.c ;;
        ndjson-slicer) host=certificates/$dir/c99/export_cone_slicer_cert.c ;;
        qldpc-bounds) host=certificates/$dir/c99/qldpc_bounds_cert.c ;;
        qldpc-square-cover) host=certificates/$dir/c99/square_cover_cert.c ;;
        qldpc-bilayer) host=certificates/$dir/c99/bilayer_cert.c ;;
        qldpc-unrestricted) host=certificates/$dir/c99/css_cert.c ;;
        ftqc-fullstack-system) host=certificates/$dir/c99/ftqc_fullstack_cert.c ;;
        heighted-place-marks) host=certificates/$dir/c99/heighted_place_mark_cert.c ;;
        gln-rh-spine) host=certificates/$dir/c99/mellin_residue_cert.c ;;
        qldpc-tilted-torus) host=certificates/$dir/c99/tilted_torus_cert.c ;;
        qldpc-folded-ribbon) host=certificates/$dir/c99/diagonal_cover_cert.c ;;
        qldpc-bilayer-plates) host=certificates/$dir/c99/plates_bilayer_cert.c ;;
        qldpc-paired-presentations) host=certificates/$dir/c99/paired_gaps_cert.c ;;
        gln-ramanujan-selberg-witnesses) host=certificates/$dir/c99/ramanujan_selberg_cert.c ;;
        gln-hecke-landau-radical) host=certificates/$dir/c99/hecke_landau_cert.c ;;
        stabilizer-renyi-rank3-floor) host=certificates/$dir/c99/renyi_floor_cert.c ;;
        stabilizer-short-shells) host=certificates/$dir/c99/walsh_shells_cert.c ;;
        stabilizer-four-lines) host=certificates/$dir/c99/four_lines_cert.c ;;
        stabilizer-inverse-cost) host=certificates/$dir/c99/inverse_cost_cert.c ;;
        qldpc-coset-realtime-decoder) host=certificates/$dir/c99/qldpc_coset_realtime_decoder_cert.c ;;
        magic-state-stabilizer-rank) host=certificates/$dir/c99/magic_state_stabilizer_rank_cert.c ;;
        qae-chebyshev-fisher-lower-bound) host=certificates/$dir/c99/qae_chebyshev_fisher_cert.c ;;
        decoder-endpoint-capacity) host=certificates/$dir/c99/decoder_endpoint_capacity_cert.c ;;
        qldpc-parity) host=certificates/$dir/c99/parity_cert.c ;;
        qldpc-strip-routes) host=certificates/$dir/c99/routes_cert.c ;;
    esac
    if [[ -v changed[$src] || -v changed[$c] || -v changed[$host] ]]; then
        [[ -f $host && -f $c && -f $src ]]
        echo "$c $src -" >> "$PLAN/pairs"
    fi
done <<'PAIRS'
sign-uncertainty SignUncertaintyHermiteFull_kernel SignUncertaintyHermiteFull
erdos-overlap overlap_check ErdosOverlapPure
degree-sensitivity degree_sensitivity_cert DegreeSensitivity
lieb-oxford lieb_oxford_cert LiebOxfordConstant
class-group class_group_rank_check ClassGroupRank11Rank3
reciprocal-fourier verify ReciprocalFourierBound
euler-hasse-selmer bsd_euler_selmer_cert UnifiedBSDCrystal
block-encoding c99/block_shift_cert BlockEncodingShift
lattice-cohomology c99/lattice_cohomology_cert LatticeCohomology
fermion-hopping c99/fermion_hopping_cert FermionHopping
quantum-kernels c99/quantum_kernels_cert QuantumKernels
molecular-block-encoding c99/molecular_block_cert MolecularBlockEncoding
reflected-factors c99/reflected_factors_cert ReflectedFactorBounds
spin-exchange spin_cert SpinExchange
heavyweight-quantum c99/heavyweight_quantum_cert HeavyweightQuantumBounds
kagome-nmr c99/kagome_nmr_cert KagomeNmrBounds
gaussian-positivity c99/gaussian_kernel_scalar GaussianKernelPositivityCore
langlands-ramanujan c99/langlands_bridge_scalar LanglandsRamanujanShtukaBridge
ndjson-slicer c99/export_cone_slicer_kernel ExportConeSlicerCore
qldpc-bounds c99/qldpc_bounds_scalar QldpcWeightFourAndBptBounds
qldpc-square-cover c99/square_cover_scalar SquareCover
qldpc-bilayer c99/bilayer_scalar BilayerCodeBounds
qldpc-unrestricted c99/unrestricted_parity_scalar Code300
ftqc-fullstack-system c99/ftqc_fullstack_scalar FtqcFullstackSystemCore
heighted-place-marks c99/heighted_place_mark_scalar HeightedPlaceMarkThresholdCore
gln-rh-spine c99/mellin_residue_scalar MellinResidueClearanceCore
qldpc-tilted-torus c99/tilted_scalar Tilted
qldpc-folded-ribbon c99/ribbon_scalar Ribbon
qldpc-bilayer-plates c99/plates_scalar Plates
qldpc-paired-presentations c99/paired_presentations_scalar PairedPresentations
gln-ramanujan-selberg-witnesses c99/ramanujan_selberg_scalar RamanujanSelbergWitnesses
gln-hecke-landau-radical c99/hecke_landau_scalar HeckeLandauRadical
stabilizer-renyi-rank3-floor c99/renyi_floor_scalar RenyiFloor
stabilizer-short-shells c99/walsh_shells_scalar WalshShells
stabilizer-four-lines c99/four_lines_scalar FourLines
stabilizer-inverse-cost c99/inverse_cost_scalar InverseCost
qldpc-coset-realtime-decoder c99/qldpc_coset_realtime_scalar QldpcCosetRealtimeDecoder
magic-state-stabilizer-rank c99/magic_state_stabilizer_rank_scalar MagicStateStabilizerRank
qae-chebyshev-fisher-lower-bound c99/qae_chebyshev_fisher_scalar QaeChebyshevFisherLowerBound
decoder-endpoint-capacity c99/decoder_endpoint_capacity_scalar DecoderEndpointCapacity
qldpc-parity c99/parity_scalar Parity
qldpc-strip-routes c99/routes_scalar Routes
PAIRS
for list in lean native pairs; do
    sort -u -o "$PLAN/$list" "$PLAN/$list"
    echo "$list ($(wc -l < "$PLAN/$list"))"
    cat "$PLAN/$list"
done
