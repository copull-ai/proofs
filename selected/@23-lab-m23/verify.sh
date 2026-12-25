#!/bin/sh
# SPDX-License-Identifier: LicenseRef-NatsukiYamaguchi-Academic-NC-1.0
# Copyright (c) 2026 Natsuki Yamaguchi | https://copull.ai
# Repository & Zero-Axiom Lean 4.36.0 Proofs: https://github.com/copull-ai/proofs
set -eu
umask 077
pkg=$(CDPATH= cd -P -- "$(dirname -- "$0")" && pwd -P)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/trism-verify-XXXXXX")
trap 'rm -rf "$tmp"' EXIT INT TERM
if [ -f "$pkg/receipts/verify.c" ]; then vsrc="$pkg/receipts/verify.c"; else vsrc="$pkg/../../scripts/verify_edition.c"; fi
cc -std=c99 -D_XOPEN_SOURCE=700 -O2 -Wall -Wextra -Werror "$vsrc" -o "$tmp/verify"
"$tmp/verify" --root "$pkg" "$@"
