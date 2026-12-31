#!/usr/bin/env bash
# SPDX-License-Identifier: MIT
# Copyright (c) 2026 Natsuki Yamaguchi | https://copull.ai
# Check the tracked inventory as well as the bytes. Requires Git and GNU coreutils.
set -euo pipefail
cd "$(dirname "$0")/.."
export LC_ALL=C
git rev-parse --is-inside-work-tree >/dev/null
git ls-files -z -- . ':(exclude)SHA256SUMS' | sort -z | xargs -0 sha256sum | cmp - SHA256SUMS
(
    cd pure-math
    git ls-files -z -- . ':(exclude)SHA256SUMS' | sort -z | xargs -0 sha256sum | cmp - SHA256SUMS
)
sha256sum --check --quiet pure-math/selected.sha256
for sums in certificates/*/SHA256SUMS; do
    (cd "$(dirname "$sums")" && sha256sum --check --quiet --strict SHA256SUMS)
done
if [[ -n $(git ls-files --others --exclude-standard) ]]; then
    echo "Unexpected untracked files. Run this in a clean checkout." >&2
    exit 1
fi
printf 'Verified %s tracked file digests plus the pure-math inventories\n' "$(wc -l < SHA256SUMS)"
