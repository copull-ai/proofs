#!/usr/bin/env bash
# SPDX-License-Identifier: MIT
# Copyright (c) 2026 Natsuki Yamaguchi | https://copull.ai | https://github.com/copull-ai/proofs
# Check the release table in a checkout with the complete Git history.
set -euo pipefail
export LC_ALL=C TZ=UTC
cd "$(dirname "$0")/.."

fail() { printf 'Release history: %s\n' "$*" >&2; exit 1; }
[[ $(git rev-parse --is-shallow-repository) == false ]] || fail 'full history required'
mapfile -t rows < <(awk '/^## / {inside=($0=="## Release History")} inside && /^\| v/ {print}' README.md)
(( ${#rows[@]} >= 14 )) || fail 'missing releases'

date_link='^\[([0-9]{4}-[0-9]{2}-[0-9]{2})\]\(https://github\.com/copull-ai/proofs/commit/([0-9a-f]{40})\)$'
source_link='^\[([A-Za-z0-9_.-]+)\]\(([A-Za-z0-9_./-]+\.(lean|c))\)'
next=$((24 + ${#rows[@]}))
newer=HEAD
declare -A seen=()
for row in "${rows[@]}"; do
    IFS='|' read -r _ version date summary links rest <<< "$row"
    version=${version// /}
    date=${date// /}
    [[ $version == "v0.$next" && -n ${summary// /} && -z $rest && $row == *' |' ]] || fail "expected v0.$next"
    [[ $summary != *']('* ]] || fail "$version source links belong in the last column"
    if [[ $date =~ $date_link ]]; then
        date=${BASH_REMATCH[1]}
        revision=${BASH_REMATCH[2]}
    else
        # The newest row cannot contain the ID of the commit introducing it.
        [[ $row == "${rows[0]}" ]] || fail "$version needs a commit link"
        revision=$(git log -1 --format=%H -S"| $version |" -- README.md)
        [[ -n $revision ]] || fail "no introducing commit for $version"
    fi
    git merge-base --is-ancestor "$revision" "$newer" || fail "$version is outside this history"
    subject=$(git show -s --format=%s "$revision")
    [[ " $subject " == *" $version "* || " $subject " == *" $version: "* || " $subject " == *" ${version#v}: "* ]] || fail "$version commit"
    newer=$revision^
    [[ $(git show -s --date=format-local:%F --format=%cd "$revision") == "$date" ]] || fail "$version date"
    additions=$(git diff --find-renames --name-status --diff-filter=A "$revision^" "$revision" --)
    lean=0
    c99=0
    links=${links# }
    while [[ $links =~ $source_link ]]; do
        token=${BASH_REMATCH[0]}
        label=${BASH_REMATCH[1]}
        path=${BASH_REMATCH[2]}
        [[ $label == "${path##*/}" ]] || fail "$version label for $path"
        [[ ! -v seen[$path] ]] || fail "$version duplicate $path"
        seen[$path]=1
        grep -Fxq -- $'A\t'"$path" <<< "$additions" || fail "$version did not add $path"
        [[ -f $path && ! -L $path && $(git cat-file -t "HEAD:$path") == blob ]] ||
            fail "$version missing at HEAD: $path"
        if [[ $path == *.lean ]]; then ((++lean)); else ((++c99)); fi
        printf '%s  %s  A  %s\n' "$version" "$revision" "$path"
        links=${links#"$token"}
        case "$links" in
            ' · '*) links=${links#' · '} ;;
            '<br>'*) links=${links#'<br>'} ;;
            ' ') links=''; break ;;
            *) fail "$version unexpected source column" ;;
        esac
        [[ -n $links ]] || fail "$version dangling separator"
    done
    [[ -z $links && $lean -gt 0 && $c99 -gt 0 ]] || fail "$version needs Lean and C99 source links"
    next=$((next - 1))
done
printf 'Verified %d release rows against their parent diffs and HEAD\n' "${#rows[@]}"
