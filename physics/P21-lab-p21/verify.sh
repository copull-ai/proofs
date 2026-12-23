#!/bin/sh
# Copyright (c) 2026 Natsuki Yamaguchi
# Licence: the terms in spec/ of the edition that contains this file.
set -eu
umask 077
pkg=$(CDPATH= cd -P -- "$(dirname -- "$0")" && pwd -P)
exec /usr/bin/python3 -ISB "$pkg/receipts/verify.py" "$@"
