#!/usr/bin/env bash
# SPDX-License-Identifier: MIT
# Copyright (c) 2026 Natsuki Yamaguchi | https://copull.ai | https://github.com/copull-ai/proofs
set -euo pipefail
export LC_ALL=C
umask 077
cd "$(dirname "$0")/.."
work=$(mktemp -d "${TMPDIR:-/tmp}/proofs-cone.XXXXXXXX")
trap 'rm -rf -- "$work"' EXIT
case $* in
    '') compressed=false ;;
    --zstd) compressed=true ;;
    *) echo "Usage: $0 [--zstd]" >&2; exit 2 ;;
esac
cc=("${CC:-cc}" -std=c99 -O2 -Wall -Wextra -Werror -pedantic-errors -Wconversion -Wsign-conversion -Wshadow -Wundef)
if [[ ${SANITIZE:-0} == 1 ]]; then
    cc+=(-fsanitize=undefined -fno-sanitize-recover=all)
fi
src=certificates/ndjson-slicer/c99
kernel=$src/export_cone_slicer_kernel.c
"${cc[@]}" "$src/export_cone_slicer_cert.c" "$kernel" -o "$work/check"
"${cc[@]}" "$src/ndjson_cone_slicer.c" "$kernel" -o "$work/host"
"${cc[@]}" "$src/verify_memberships.c" "$kernel" -o "$work/members"
"${cc[@]}" scripts/ndjson_zst_slicer.c -o "$work/slicer"
"${cc[@]}" -DNDJSON_INDEXED scripts/ndjson_zst_slicer.c -o "$work/indexed"
if "$compressed"; then
    "${cc[@]}" -DNDJSON_INDEXED -DNDJSON_ZSTD scripts/ndjson_zst_slicer.c "${ZSTD_LIB:--lzstd}" -o "$work/indexed-zstd"
    "${cc[@]}" -DNDJSON_ZSTD scripts/ndjson_zst_slicer.c "${ZSTD_LIB:--lzstd}" -o "$work/slicer-zstd"
fi

# The host must actually require its generated transition.
if "${cc[@]}" "$src/ndjson_cone_slicer.c" -o "$work/unlinked" 2>"$work/ld.log"; then
    echo 'Slicer linked without a transition' >&2
    exit 1
fi
grep -Fq 'l_ConeReplay_exportConeStepKernel' "$work/ld.log"
if "${cc[@]}" "$src/indexed_cone_slicer.c" -o "$work/detached" 2>"$work/ld-indexed.log"; then
    echo 'Indexed slicer linked without a transition' >&2
    exit 1
fi
grep -Fq 'l_ConeReplay_exportConeStepKernel' "$work/ld-indexed.log"
if "${cc[@]}" "$src/verify_memberships.c" -o "$work/detached-member" 2>"$work/ld-member.log"; then
    echo "Expected the membership verifier to require the generated transition" >&2
    exit 1
fi
grep -Fq 'l_ConeReplay_exportConeStepKernel' "$work/ld-member.log"
rs=certificates/ndjson-slicer/rust
compiler=("${RUSTC:-rustc}" --edition 2021 -D warnings -O)
"${compiler[@]}" --crate-type=lib "$rs/export_cone_slicer.rs" -o "$work/libexport_cone_slicer.rlib"
"${compiler[@]}" "$rs/check_and_slice.rs" --extern "export_cone_slicer=$work/libexport_cone_slicer.rlib" -o "$work/rust"
"${compiler[@]}" --test "$rs/word_parity.rs" -o "$work/word-parity"
"$work/word-parity"
cd "$work"
./check > report
grep -Fq '"vectors":155296' report
grep -Fq '"traces":134217728,"trace_calls":1442840576' report
grep -Fq '"ok":true' report
cat report

# A format fixture. Target refers to Witness and its type P. Extra and
# the unreferenced constant expression belong outside that dependency set.
cat > input <<'INPUT'
{"meta":{"format":{"version":"3.1.0"}}}
{"in":1,"str":{"pre":0,"str":"Extra"}}
{"ie":0,"sort":0}
{"axiom":{"name":1,"levelParams":[],"type":0,"isUnsafe":false}}
{"in":2,"str":{"pre":0,"str":"P"}}
{"in":3,"str":{"pre":0,"str":"Witness"}}
{"in":4,"str":{"pre":0,"str":"Target"}}
{"axiom":{"name":2,"levelParams":[],"type":0,"isUnsafe":false}}
{"const":{"name":1,"us":[]},"ie":1}
{"const":{"name":2,"us":[]},"ie":2}
{"axiom":{"name":3,"levelParams":[],"type":2,"isUnsafe":false}}
{"const":{"name":3,"us":[]},"ie":3}
{"thm":{"name":4,"levelParams":[],"type":2,"value":3}}
INPUT
cat > expected <<'OUTPUT'
{"meta":{"format":{"version":"3.1.0"}}}
{"ie":0,"sort":0}
{"in":1,"str":{"pre":0,"str":"P"}}
{"in":2,"str":{"pre":0,"str":"Witness"}}
{"in":3,"str":{"pre":0,"str":"Target"}}
{"axiom":{"name":1,"levelParams":[],"type":0,"isUnsafe":false}}
{"const":{"name":1,"us":[]},"ie":1}
{"axiom":{"name":2,"levelParams":[],"type":1,"isUnsafe":false}}
{"const":{"name":2,"us":[]},"ie":2}
{"thm":{"name":3,"levelParams":[],"type":1,"value":2}}
OUTPUT
printf '0 0 Target\n1 0 Extra\n2 0 ~0,1\n' > lanes
printf '0 13 Target\n' > cuts
sed 's/"Extra"/"Other"/' input > changed
sed 's/"name":3,"us"/"name":6,"us"/' input > forward
sed 's/3\.1\.0/3.2.0/' input > revision
sed 's/"ie":2/"ie":4/' input > gap
printf '0 0 Target\n0 1 Extra\n' > mixed
reject() {
    local why=$1 rc=0
    shift
    "$@" > rejected.out 2> rejected.err || rc=$?
    if (( rc == 0 || rc >= 128 )) || [[ ! -s rejected.err ]]; then
        echo "Expected a diagnostic for $why" >&2
        exit 1
    fi
}

check_stream() {
    local exe=$1 tag=$2
    "$exe" --root Target < input > "$tag.plan" 2> "$tag.log"
    "$exe" --slice "$tag.plan" 0 < input > "$tag.result" 2> "$tag.slice"
    cmp expected "$tag.result"
    grep -Fq '"sha256":"ab8a4c922327e7b7e276b18c9eac4e8594443ab447f12e64fe45963af038b7b2"' "$tag.slice"
    grep -Fq '"events":22,"state":"0000000400000009"' "$tag.slice"
    "$exe" --audit "$tag.plan" 0 < input > "$tag.audit"
    sed 's/"mode":"slice"/"mode":"audit"/' "$tag.slice" > want.audit
    cmp want.audit "$tag.audit"
    "$exe" --summary "$tag.plan" 0 > "$tag.summary"
    grep -Fq '"source_rows":12,"rows":9' "$tag.summary"
    "$exe" --plan lanes < input > "$tag.lanes" 2> "$tag.lanes.log"
    "$exe" --slice "$tag.lanes" 0,1,2 < input > "$tag.all" 2> "$tag.all.log"
    cmp input "$tag.all"
    "$exe" --slice "$tag.lanes" 0 < input > "$tag.partial" 2> "$tag.partial.log"
    cmp expected "$tag.partial"
    "$exe" --plan cuts < input > "$tag.cut" 2> "$tag.cut.log"
    reject 'implicit proof cut' "$exe" --slice "$tag.cut" 0 < input
    "$exe" --slice "$tag.cut" 0 --allow-cuts < input > "$tag.stub" 2> "$tag.stub.log"
    grep -Fq '"theorems":0,"axioms":1,"stubs":1' "$tag.stub.log"
    grep -Fxq '{"axiom":{"isUnsafe":false,"levelParams":[],"name":2,"type":1}}' "$tag.stub"
    reject 'input changed between passes' "$exe" --audit "$tag.plan" 0 < changed
    reject 'missing target' "$exe" --root Unknown < input
    reject 'reserved lane' "$exe" --summary "$tag.plan" 64
    reject 'inactive lane' "$exe" --summary "$tag.plan" 1
    reject 'mixed cut policy' "$exe" --plan mixed < input
    reject 'forward name' "$exe" --root Target < forward
    reject 'unsupported revision' "$exe" --root Target < revision
    reject 'nonconsecutive identifiers' "$exe" --root Target < gap
    printf 'NDP2' > short
    reject 'truncated plan' "$exe" --summary short 0
    cp "$tag.plan" trailing
    printf x >> trailing
    reject 'plan with trailing data' "$exe" --summary trailing 0
}
check_stream ./host host
check_stream ./slicer single
for ext in plan summary result slice audit lanes all stub; do cmp "host.$ext" "single.$ext"; done
./check --vectors | ./rust --self-test > checked
grep -Fq '"vectors":155296,"vector_sha256":"98b9921040cafe6784121bb5f6fdc59dc9ca5ba10c54364c97060600850f157d"' checked
grep -Fq '"ok":true' checked
cat checked
# Verify a pinned cover in one forward pass, without rebuilding the graph.
printf '0 0 Target\n1 0 ~0\n' > cover
./slicer --plan cover < input > cover.ndp 2> cover.plan
body=d24ba3d21ea40633c02d33f4bdfdb20120e068460a8af219e73e8c5c7415e147
./members cover.ndp cover "$body" --theorems < input > found 2> ledger
printf '4\t13\t4\t0000000000000001\n' > want
cmp found want
grep -Fq '"cover":"0000000000000003"' ledger
grep -Fq '"wire_edges":17' ledger
grep -Fq '"target_names":1,"target_rows":1,"residual_seeds":3' ledger
grep -Fq '"closure":true,"covered":true' ledger
./members cover.ndp cover "$body" < input > count
cmp ledger count
reject 'wrong external plan digest' ./members cover.ndp cover "$(printf '%064d' 0)" < input
grep -Fq 'does not match external body digest' rejected.err
reject 'changed source for cover' ./members cover.ndp cover "$body" < changed
grep -Fq 'source digest differs' rejected.err
printf '0 0 Missing\n1 0 ~0\n' > missing
reject 'missing seed' ./members cover.ndp missing "$body" < input
grep -Fq 'unresolved target' rejected.err
printf '0 0 Target\n1 0 Witness\n2 0 ~0,1\n' > with_axiom
./slicer --plan with_axiom < input > with_axiom.ndp 2> with_axiom.log
reject 'axiom in theorem list' ./members with_axiom.ndp with_axiom \
    71ff72c80e0cc92ffed9debfbb57b7a3da312090fab2ed543b3af1bf9786a344 --theorems < input
grep -Fq 'requested target is not a theorem' rejected.err

check_stream ./rust mirror
for ext in plan summary result slice audit lanes all stub; do cmp "host.$ext" "mirror.$ext"; done
# Each implementation must also consume the other one's binary plan.
./host --audit mirror.plan 0 < input > first
./rust --audit host.plan 0 < input > second
cmp first second
cmp host.audit second
# Replay the same plan from the plain or compressed frame index.
check_index() {
    local tool=$1 data=$2 index=$3 tag=$4
    local hash=48ad86d5607aed22389e9a71aac1322095135dd32e0a4149e2e27b5f851b1bfb
    "$tool" verify "$data" "$index" "$hash" > "$tag.verified"
    "$tool" extract "$data" "$index" 2 4 > "$tag.range"
    sed -n '2,4p' input > "$tag.expected"
    cmp "$tag.expected" "$tag.range"
    "$tool" plan "$data" "$index" lanes "$tag.plan" "$tag.roots" "$tag.hist" > "$tag.info"
    cmp "$tag.plan" mirror.lanes
    "$tool" emit "$data" "$index" mirror.lanes 0 - preserve > "$tag.part" 2> "$tag.log"
    cmp expected "$tag.part"
    grep -Fq '"events":22,"state":"0000000400000009"' "$tag.log"
    "$tool" emit "$data" "$index" "$tag.plan" 0,1,2 - preserve > "$tag.all" 2> "$tag.all.log"
    cmp input "$tag.all"
    "$tool" link "$data" "$index" "$tag.plan" 0 expected "$tag.ledger" > "$tag.link"
    grep -Fq '"match":true' "$tag.link"
    reject 'candidate with extra input' "$tool" link "$data" "$index" "$tag.plan" 0 input "$tag.extra"
    reject 'indexed implicit proof cut' "$tool" emit "$data" "$index" host.cut 0 digest
    grep -Fq 'requires --allow-cuts' rejected.err
    "$tool" emit "$data" "$index" host.cut 0 - preserve --allow-cuts > "$tag.stub" 2> "$tag.stub.log"
    cmp mirror.stub "$tag.stub"
    reject 'unmarked boundary' "$tool" link "$data" "$index" host.cut 0 "$tag.stub" "$tag.implicit"
    "$tool" link "$data" "$index" host.cut 0 "$tag.stub" "$tag.boundary" --allow-cuts > "$tag.join"
    grep -Fq '"linked":1' "$tag.join"
    awk -F '\t' 'NR==2 {ok=($8==$9 && $10==$11 && length($8)==64 && length($10)==64)}
         END {exit !(NR==2 && ok)}' "$tag.boundary"
    sed '$s/"type":1/"type":0/' "$tag.stub" > "$tag.altered"
    reject 'changed boundary type' "$tool" link "$data" "$index" host.cut 0 "$tag.altered" "$tag.bad" --allow-cuts
    grep -Fq 'axiom type or fields changed' rejected.err
}
./indexed index input input.idx 1 > input.index
check_index ./indexed input input.idx plain
reject 'index already exists' ./indexed index input input.idx 1
reject 'changed source after indexing' ./indexed verify changed input.idx

if "$compressed"; then
    head -c 195 input | zstd -q -c > frames
    tail -c +196 input | zstd -q -c >> frames
    ./slicer-zstd --root Target < frames > z.plan 2> z.log
    cmp host.plan z.plan
    ./slicer-zstd --slice z.plan 0 < frames > z.result 2> z.slice
    cmp host.result z.result
    cmp host.slice z.slice
    ./indexed-zstd pack frames indexed.zst packed.idx 1 4 0 > compressor.log
    check_index ./indexed-zstd indexed.zst packed.idx packed
    n=$(wc -c < frames)
    dd if=frames of=truncated bs=1 count=$((n-1)) 2>/dev/null
    reject 'short final frame' ./slicer-zstd --root Target < truncated
    reject 'short input to pack' ./indexed-zstd pack truncated bad.zst bad.idx 1 4 0
    printf x >> frames
    reject 'trailing bytes' ./slicer-zstd --root Target < frames
fi
printf 'Stream, frame index, coverage, union, boundary, explicit cuts and rejection tests passed.\n'
