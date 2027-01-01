#!/usr/bin/env bash
# SPDX-License-Identifier: MIT
# Copyright (c) 2026 Natsuki Yamaguchi
# Compare a changed source or certifier with its paired compiler output.
set -euo pipefail
export LEAN_NUM_THREADS=1 RAYON_NUM_THREADS=1
: "${PLAN:?}"
out=$(mktemp -d "$PLAN/outputs.XXXXXXXX")
while read -r cert src digest; do
    echo "=== $cert $src ==="
    unit=${src##*/}
    unit=${unit%.lean}
    flags=()
    # These slices include identifiers assigned during synchronous elaboration.
    if [[ $unit == ReciprocalFourierBound || $unit == LatticeCohomology || $unit == QuantumKernels ||
          $unit == MolecularBlockEncoding || $unit == ReflectedFactorBounds ||
          $unit == SpinExchange || $unit == HeavyweightQuantumBounds || $unit == KagomeNmrBounds ||
          $unit == GaussianKernelPositivityCore || $unit == LanglandsRamanujanShtukaBridge ||
          $unit == ExportConeSlicerCore || $unit == QldpcWeightFourAndBptBounds ||
          $unit == SquareCover || $unit == BilayerCodeBounds || $unit == Code300 ||
          $unit == FtqcFullstackSystemCore || $unit == HeightedPlaceMarkThresholdCore ||
          $unit == MellinResidueClearanceCore || $unit == Tilted || $unit == Ribbon ||
          $unit == Plates || $unit == PairedPresentations ||
          $unit == RamanujanSelbergWitnesses || $unit == HeckeLandauRadical ||
          $unit == RenyiFloor || $unit == WalshShells || $unit == FourLines ||
          $unit == InverseCost || $unit == QldpcCosetRealtimeDecoder ||
          $unit == MagicStateStabilizerRank ||
          $unit == QaeChebyshevFisherLowerBound ||
          $unit == DecoderEndpointCapacity || $unit == Parity || $unit == Routes ]]; then
        flags=(-j1 -DElab.async=false)
    fi
    lean "${flags[@]}" --root="${src%/*}" -o "$out/$unit.olean" -c "$out/$unit.c" "$src"
    if [[ $digest != - ]]; then
        # A certifier may contain slices from two distinct modules.
        count=$(awk -v c="$cert" '$1==c {n++} END {print n+0}' "$PLAN/registry")
        [[ $(grep -c '^/\* Lean 4\.36\.0 Unmodified Scalar Slice ' "$cert") == "$count" ]]
        if (( count > 1 )); then
            index=$(awk -v c="$cert" -v s="$src" '$1==c {n++; if ($2==s) print n}' "$PLAN/registry")
            awk -v p="$index" '
                /^\/\* Lean 4\.36\.0 Unmodified Scalar Slice / {n++; if (n==p) keep=1}
                keep {print}
                keep && /^#pragma GCC diagnostic pop/ {getline; print; exit}
            ' "$cert" > "$out/$unit.slice"
            cert=$out/$unit.slice
            printf '%s  %s\n' "$digest" "$cert" | sha256sum --check --quiet
        fi
    fi
    result=$("$RUNNER_TEMP/slice_verbatim" "$cert" "$out/$unit.c")
    echo "$result"
    if [[ $unit == UnifiedBSDCrystal ]]; then
        [[ $result == "ok  $cert  1 slice(s), 8 definitions (230 lines) verbatim, 0 forward declarations" ]]
    fi
done < "$PLAN/pairs"
