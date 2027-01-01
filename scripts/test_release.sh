#!/usr/bin/env bash
# SPDX-License-Identifier: MIT
# Copyright (c) 2026 Natsuki Yamaguchi | https://copull.ai | https://github.com/copull-ai/proofs
# Exercise the release inventory, cross-references and negative controls.
set -euo pipefail
export LC_ALL=C
umask 077
cd "$(dirname "$0")/.."
work=$(mktemp -d "${TMPDIR:-/tmp}/proofs-inventory.XXXXXXXX")
trap 'rm -rf -- "$work"' EXIT
work=$(cd "$work" && pwd -P)
case "$work/" in "$PWD/"*) echo 'Set TMPDIR outside the checkout' >&2; exit 2 ;; esac
"${CC:-cc}" -std=c99 -D_XOPEN_SOURCE=700 -pedantic-errors -O2 -Wall -Wextra -Werror \
    -Wconversion -Wsign-conversion -Wshadow -Wundef scripts/verify_edition.c -o "$work/verify"
digest() {
    if command -v sha256sum >/dev/null; then sha256sum "$1"; else shasum -a 256 "$1"; fi | cut -d' ' -f1
}
pin=$(digest SHA256SUMS)
"$work/verify" --release --root . --manifest "$pin"
reject() {
    local why=$1 rc=0
    shift
    "$work/verify" --release --root . "$@" > "$work/log" 2>&1 || rc=$?
    if (( rc == 0 || rc >= 128 )) || ! grep -Fq "STOP $why" "$work/log"; then
        cat "$work/log" >&2
        echo "Expected rejection for $why" >&2
        exit 1
    fi
    printf 'ok  rejected %s\n' "$why"
}
reject 'release manifest digest' --manifest "$(printf '%064d' 0)"

# Only the small metadata files change. Link read-only test inputs where
# possible, including the large compressed traces. Cross-device runs copy them.
mkdir "$work/copy"
cut -c67- SHA256SUMS > "$work/paths"
awk '!/\.(lean|c|rup|rup\.gz|blif|v|txt|cnf|mig)$/ { print }' "$work/paths" > "$work/edits"
tar -cf - -T "$work/edits" SHA256SUMS | tar -xf - -C "$work/copy"
while IFS= read -r path; do
    case "$path" in
        *.lean|*.c|*.rup|*.rup.gz|*.blif|*.v|*.txt|*.cnf|*.mig)
            dest="$work/copy/$path"
            if [[ ! -d ${dest%/*} ]]; then mkdir -p "${dest%/*}"; fi
            ln "$path" "$dest" 2>/dev/null || cp "$path" "$dest" ;;
    esac
done < "$work/paths"
cd "$work/copy"
"$work/verify" --release --root . --manifest "$pin"
printf 'extra\n' > unexpected.txt
reject 'release inventory'
mv unexpected.txt "$work/unexpected.txt"
ln -s README.md alias.md
reject 'release file type'
mv alias.md "$work/alias.md"
cp SHA256SUMS "$work/clean"
# A renamed notice with the original bytes and a recomputed inventory entry
# must still refer to the exact source file next to it.
notice=certificates/kagome-nmr/proof/KagomeNmrBounds.lean.license
misplaced=certificates/kagome-nmr/proof/KagomeNmrBounds.lean.prior.license
mv "$notice" "$misplaced"
awk -v file="$notice" -v nextfile_name="$misplaced" \
    'substr($0,67)==file {$0=substr($0,1,66) nextfile_name} {print}' "$work/clean" > SHA256SUMS
reject 'notice without source' --manifest "$(digest SHA256SUMS)"
mv "$misplaced" "$notice"
cp "$work/clean" SHA256SUMS
substitute() {
    local file=$1 command=$2 why=$3 sha
    cp "$file" "$work/original"
    sed "$command" "$work/original" > "$work/edit"
    mv "$work/edit" "$file"
    if cmp -s "$work/original" "$file"; then
        echo "No change in $file" >&2
        exit 1
    fi
    # Recompute the file's line so that the deeper semantic check is reached.
    sha=$(digest "$file")
    awk -v file="$file" -v sha="$sha" 'substr($0,67)==file {$0=sha substr($0,65)} {print}' \
        "$work/clean" > SHA256SUMS
    reject "$why"
    mv "$work/original" "$file"
    cp "$work/clean" SHA256SUMS
}
substitute CITATION.cff 's/^version: "0.42"/version: "0.41"/' 'citation version'
substitute CITATION.cff 's/^title: "/title: "Other /' 'citation title'
substitute CONTRIBUTIONS.json 's/"introduced": "0.42"/"introduced": "0.41"/' 'introduced'
substitute CATALOGUE_MANIFEST.json 's/ AND CC-BY-NC-4.0//' 'licence suffix'
substitute lean-toolchain 's/4\.36\.0/4.35.0/' 'Lean toolchain'
substitute CONTRIBUTIONS.json 's/l_Bridge_UnitProduct_step/l_Bridge_UnitProduct_other/' 'generated definition missing'
substitute CONTRIBUTIONS.json 's/"kernel_sha256": "./"kernel_sha256": "x/' 'kernel_sha256'
substitute CONTRIBUTIONS.json 's/"guide_sha256": "./"guide_sha256": "x/' 'guide_sha256'
substitute CONTRIBUTIONS.json 's/"manual_sha256": "./"manual_sha256": "x/' 'manual_sha256'
substitute CONTRIBUTIONS.json 's/"diagnosis_sha256": "./"diagnosis_sha256": "x/' 'diagnosis_sha256'
substitute CONTRIBUTIONS.json 's/"indexed_sha256": "./"indexed_sha256": "x/' 'indexed_sha256'
substitute CONTRIBUTIONS.json 's/"replay_sha256": "./"replay_sha256": "x/' 'replay_sha256'
substitute CONTRIBUTIONS.json 's/"membership_sha256": "./"membership_sha256": "x/' 'membership_sha256'
substitute CONTRIBUTIONS.json 's/"observations_sha256": "./"observations_sha256": "x/' 'observations_sha256'
substitute CONTRIBUTIONS.json 's/sixty_four\.ids/other_control.ids/' 'path'
substitute CATALOGUE_MANIFEST.json 's/"source_sha256": "./"source_sha256": "x/' 'source_sha256'
# Rebind both the file and its index entry after a change. The comparisons
# below exercise arithmetic and cross-references past the digest checks.
alter_record() {
    local cmd=$1 why=$2 record=${3:-whole-export.json}
    if [[ $record != docs/OBSERVATIONS.json ]]; then
        record=certificates/ndjson-slicer/receipts/$record
    fi
    local old new book
    cp "$record" "$work/pristine"
    cp CONTRIBUTIONS.json "$work/book"
    sed "$cmd" "$work/pristine" > "$work/edit"
    mv "$work/edit" "$record"
    old=$(digest "$work/pristine")
    new=$(digest "$record")
    test "$old" != "$new"
    sed "s/$old/$new/g" "$work/book" > "$work/edit"
    mv "$work/edit" CONTRIBUTIONS.json
    book=$(digest CONTRIBUTIONS.json)
    awk -v file="$record" -v sha="$new" -v book="$book" '
        substr($0,67)==file {$0=sha substr($0,65)}
        substr($0,67)=="CONTRIBUTIONS.json" {$0=book substr($0,65)}
        {print}' "$work/clean" > SHA256SUMS
    reject "$why"
    mv "$work/pristine" "$record"
    mv "$work/book" CONTRIBUTIONS.json
    cp "$work/clean" SHA256SUMS
}
alter_record 's/"app_excess_lower_bound": 59608599/"app_excess_lower_bound": 59608598/' 'application lower bound'
alter_record 's/"excess_lower_bound": 9316054/"excess_lower_bound": 9316053/' 'lambda lower bound'
alter_record 's/"linked": 1317/"linked": 1316/' 'prefix policy'
alter_record 's/"positive": 29984241027/"positive": 29984241026/' 'combined membership'
alter_record 's/"mismatches": 0/"mismatches": 1/' 'per-source membership'
alter_record 's/"comparator_sha256": "./"comparator_sha256": "x/' 'comparator_sha256'
alter_record 's/"covered": true/"covered": false/' 'coverage totals' coverage-checks.json
alter_record 's/"checker_invoked_by_this_test": false/"checker_invoked_by_this_test": true/' 'paired stream scope' paired-period.json
alter_record 's/"identical": true/"identical": false/' 'paired stream scope' paired-period.json
alter_record 's/"suffix_missing": 0/"suffix_missing": 1/' 'source partition' physical-partition.json
alter_record 's/"typed_import_obligations": 111715/"typed_import_obligations": 111716/' 'import obligations' physical-partition.json
alter_record 's/"unique_direct_names": 309/"unique_direct_names": 310/' 'distinct obligations' docs/OBSERVATIONS.json
alter_record 's/"con_leche_compare": 0/"con_leche_compare": 1/' 'individual check exit' docs/OBSERVATIONS.json
alter_record 's/"justified": 234/"justified": 235/' 'selected positions' docs/OBSERVATIONS.json
alter_record 's/"extra_challenge_names": 19/"extra_challenge_names": 18/' 'diagnostic scope' docs/OBSERVATIONS.json
alter_record 's/"required_explicit_lane_edges": 133656784438/"required_explicit_lane_edges": 133656784437/' 'diagnostic totals' docs/OBSERVATIONS.json
alter_record 's/"excess": 59608599/"excess": 59608598/' 'application excess' docs/OBSERVATIONS.json
alter_record 's/"excess_lower_bound": 9316054/"excess_lower_bound": 9316053/' 'lambda census' docs/OBSERVATIONS.json
alter_record 's/"original_pair_run": "[^"]*"/"original_pair_run": "unknown"/' 'original_pair_run'
alter_record 's/"peak_rss_kib": 29257632/"peak_rss_kib": 29257633/' 'literal prefix check'
alter_record 's/"kernel_sha256": "./"kernel_sha256": "x/' 'kernel_sha256'
alter_record 's/"original_bytes": 51291788155/"original_bytes": 51291788156/' 'literal partition'
alter_record 's/"dense_bytes": 49276155045/"dense_bytes": 49276155046/' 'projection lengths'
alter_record 's/"type_ids": 107520/"type_ids": 107521/' 'typed imports'
alter_record 's/"checked_edges": 1856775944/"checked_edges": 1856775943/' 'projection link' docs/OBSERVATIONS.json
alter_record 's/"0": 41556/"0": 41557/' 'parameter groups'
alter_record 's/"comparison_exit": 0/"comparison_exit": 1/' 'group run record'
alter_record 's/"challenge_slice_sha256": "./"challenge_slice_sha256": "x/' 'challenge_slice_sha256'
alter_record 's/"con_leche": 0/"con_leche": 1/' 'individual log exit'
alter_record 's/"exit": 2/"exit": 1/' 'boundary controls'
alter_record 's/"whole_export_accepted": false/"whole_export_accepted": true/' 'unsplit comparison'
alter_record 's/"by_ordinal": "1/"by_ordinal": "4/' 'ordinal classification' docs/OBSERVATIONS.json
alter_record 's/"by_ordinal": "11111101/"by_ordinal": "11111011/' 'ordinal_tsv_sha256' docs/OBSERVATIONS.json
alter_record 's/"ordinal_with_rows_sha256": "./"ordinal_with_rows_sha256": "x/' 'ordinal_with_rows_sha256' docs/OBSERVATIONS.json
alter_record 's/"num": 10709948/"num": 10709947/' 'constructor partition' docs/OBSERVATIONS.json
alter_record 's/"producer_units": 59/"producer_units": 58/' 'input graph' docs/OBSERVATIONS.json
alter_record 's/"Sol030_source_declarations": 40151/"Sol030_source_declarations": 40150/' 'first suffix unit' docs/OBSERVATIONS.json
alter_record 's/"local_declarations": 1314329/"local_declarations": 1314328/' 'writer partition' docs/OBSERVATIONS.json
alter_record 's/"unresolved": 0/"unresolved": 1/' 'typed questions' docs/OBSERVATIONS.json
alter_record 's/"acyclic": true/"acyclic": false/' 'input graph' docs/OBSERVATIONS.json
alter_record 's/"first_line": 999198/"first_line": 999199/' 'native segment interval' docs/OBSERVATIONS.json
alter_record 's/"all_comparisons_accounted_for": true/"all_comparisons_accounted_for": false/' 'modular comparisons'
alter_record 's/"producer_dependencies": 1,/"producer_dependencies": 2,/' 'ordered producer range'
alter_record 's/"predecessor": "Frontier"/"predecessor": "Sol029"/' 'predecessor'
alter_record 's/"producer_exit": 0/"producer_exit": 1/' 'checked declaration groups'
alter_record '/"checks_completed": {/,/^  }/s/"comparison_exit": 0/"comparison_exit": 1/' 'local statement witnesses'
alter_record 's/"statement_holes": 101318/"statement_holes": 101317/' 'local statement witnesses'
alter_record 's/"alternate_input_sha256": "./"alternate_input_sha256": "x/' 'alternate_input_sha256'
alter_record 's/"native_constants": 2375809/"native_constants": 2375808/' 'producer census'
alter_record 's/"initial_placeholders": 14167/"initial_placeholders": 0/' 'question witnesses'
alter_record 's/"theorem_answers": 516/"theorem_answers": 515/' 'question witnesses'
alter_record 's/"mask": 6,/"mask": 3,/' 'question membership'
alter_record 's/"distinct_groups": 152302/"distinct_groups": 438365/' 'distinct selected groups'
alter_record 's/"units_with_answers": 41/"units_with_answers": 59/' 'answer sources'
alter_record 's/"unit_tsv_sha256": "./"unit_tsv_sha256": "x/' 'unit_tsv_sha256'
alter_record 's/"target_positions_sha256": "./"target_positions_sha256": "x/' 'target_positions_sha256'
alter_record 's/"native_adjudications": 126/"native_adjudications": 129/' 'command census'
alter_record 's/"producer_stdout_sha256": "[0-9a-f]/"producer_stdout_sha256": "0/' 'ordered_sha256'
alter_record 's/"evidence_sha256": "./"evidence_sha256": "x/' 'evidence_sha256' docs/OBSERVATIONS.json
alter_record 's/"native_ledger_sha256": "./"native_ledger_sha256": "x/' 'native_ledger_sha256' docs/OBSERVATIONS.json
alter_record 's/"essential_calls": 127/"essential_calls": 130/' 'composition calls' docs/OBSERVATIONS.json
alter_record 's/"discharged_by_actual_theorems": 111715/"discharged_by_actual_theorems": 111714/' 'composition coverage' docs/OBSERVATIONS.json
alter_record 's/"single_arena_run": false/"single_arena_run": true/' 'composition scope' docs/OBSERVATIONS.json
alter_record 's/"requires_correct_data_translation": true/"requires_correct_data_translation": false/' 'composition scope' docs/OBSERVATIONS.json
alter_record 's/"Quot.sound"/"other"/' 'export assumptions' docs/OBSERVATIONS.json
alter_record 's/"decl_first": 1325687/"decl_first": 1325686/' 'original unit coverage' docs/OBSERVATIONS.json
alter_record 's/"public_axiom_answers": 0/"public_axiom_answers": 1/' 'unresolved checks' docs/OBSERVATIONS.json
alter_record 's/"requested_theorems": 3858/"requested_theorems": 3857/' 'final answers' docs/OBSERVATIONS.json

"$work/verify" --release --root . --manifest "$pin"
