# Charging a segment once

Use a persistent visit bit to suppress a second charge. Test availability and headroom separately.

## Experiment

Traverse twice and feed the first flag into the next call.

Run ./verify.sh in the extracted directory on a POSIX host with an ISO C99 compiler (zero Python required). The number after u gives the unsigned bit width.

## By hand

A segment of length 12 contributes 12 and then 0.

## Conditions

Nonzero flags are true. Only the first traversal contributes its length.

## Limits

Resetting the visit bit is the caller’s responsibility.

## Order and width

B53_fits64 → lesson_b53_fits64(source u64, sink u64, amount u64) → u64

B53_insert64 → lesson_b53_insert64(identical u64, edge u64, shared u64) → u64

B53_level64 → lesson_b53_level64(exchange u64, left u64, right u64) → u64

B54_cost64 → lesson_b54_cost64(seen u64, length u64) → u64

B54_flag64 → lesson_b54_flag64(at_meter u64, prior u64) → u64

## Scope of replay

This independent worksheet compares C generated from an archived reference, the C99 exercise and Python integers on the inputs counted below. Rows are distinct within each function. Local replay compares the last two on a separate finite sample. The proof folder contains the original Lean sources. The file receipts/originals.json identifies both Lean 4.36 image checks. These proofs do not establish universal equivalence of the exercise code.

B53_fits64   ·   5733   ·   TwinLink.fits64

B53_insert64   ·   5733   ·   TwinLink.insert64

B53_level64   ·   5733   ·   TwinLink.level64

B54_cost64   ·   4637   ·   SingleMeter.cost64

B54_flag64   ·   4637   ·   SingleMeter.flag64
