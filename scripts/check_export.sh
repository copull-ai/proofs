#!/usr/bin/env bash
# SPDX-License-Identifier: MIT
# Copyright (c) 2026 Natsuki Yamaguchi | https://copull.ai | https://github.com/copull-ai/proofs
# Called by verify_zero_axiom --nanoda, after it has enumerated the public theorems.
set -euo pipefail
module=${1:?expected a Lean module}
work=${LEAN_PATH:?expected an isolated directory}
[[ $work == /* && -s $work/$module.olean && -s $work/public.txt ]]
bin=$(lean --print-prefix)/bin
mapfile -t roots < "$work/public.txt"
(( ${#roots[@]} > 0 ))
[[ -n ${roots[0]} ]]
[[ $("$bin/nanoda_bin" --help | sed -n '1p') == 'nanoda_bin 0.4.17' ]]
"$bin/leanexport" "$module" -- "${roots[@]}" > "$work/export.ndjson"
cd "$work"
head -n 1 export.ndjson | grep -Fq '"exporter":{"name":"lean4export","version":"3.1.0"}'
head -n 1 export.ndjson | grep -Fq '"version":"4.36.0"'
if grep -Fq '"axiom"' export.ndjson; then
    echo "Unexpected axiom in export of $module" >&2
    exit 1
fi
cat > config.json <<'JSON'
{
  "export_file_path": "export.ndjson",
  "use_stdin": false,
  "permitted_axioms": [],
  "unpermitted_axiom_hard_error": true,
  "nat_extension": true,
  "string_extension": true,
  "pp_declars": [],
  "pp_output_path": "printer.txt",
  "pp_to_stdout": false,
  "print_success_message": true
}
JSON
: > printer.txt
ulimit -S -s 131072
result=$("$bin/nanoda_bin" config.json)
if [[ ! $result =~ Checked[[:space:]]+([0-9]+)[[:space:]]+declarations[[:space:]]+with[[:space:]]+no[[:space:]]+errors ]]; then
    printf '%s\n' "$result" >&2
    exit 1
fi
count=${BASH_REMATCH[1]}
(( count >= ${#roots[@]} ))
printf '%s  public theorems=%d  checked declarations=%d\n' "$module" "${#roots[@]}" "$count"
rm -f -- export.ndjson config.json printer.txt public.txt
