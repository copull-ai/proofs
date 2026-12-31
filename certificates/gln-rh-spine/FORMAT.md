# File Formats and Verification Scope (Version 1)

[Usage guide](README.md) · [C99 implementation](c99/ndjson_spine_extractor.c)

## General conventions

- Text tables are strict UTF-8 tab-separated values (`\t`), with `LF` or `CRLF` line endings, no empty lines, no comments, no `NUL` or control bytes, and unsigned 64-bit decimal integers without signs or separators.
- Identifiers are compared by exact byte equality (`Sim.s:1` and `Sim.n:1` remain distinct).
- Vertex and group indices are 1-based (`1..200000` vertices, `0..2000000` edges, up to `513` units including `Core`, `16,384` bytes max line length, `512 MiB` dynamic memory cap).
- Exit codes: `0` verification passed; `2` format, range, or consistency violation; `3` terminal unreachable; `4` proved minimum vertex count exceeds `--budget`; `5` step/resource cap reached (inconclusive); `6` I/O failure. Existing readable output paths are never overwritten.

## Dependency graphs (`--graph`) and manifests (`--manifest`)

`--graph` TSV format:

```text
graph-v1 N M
v id group kind name
... (N vertex rows, id = 1..N contiguous)
e user dependency role
... (M unique directed edges)
```

Declaration `kind` codes (`0..8`): `0 thm`, `1 def`, `2 ind`, `3 ctor`, `4 rec`, `5 opaque`, `6 axiom`, `7 quot`, `8 external`. Edge `role` bitmasks: `1 value`, `2 type`, `3 both`. In `--mode statement`, theorem outgoing edges follow only `type` bits while non-theorem declarations follow all edges. Multi-vertex groups allow only mutual `def` blocks or `ind/ctor/rec` families; cycles in the condensed group graph and self-loops on singleton groups are rejected.

`--manifest` extends each vertex row with producer metadata:

```text
manifest-v1 N M
v id group kind name unit source_line offset length safety levels type_key body_key
```

Binary CSR files (`SPCSR001` / `SPMAN001`) are produced by `pack` in little-endian canonical byte order without struct padding; `fingerprint` prints their lowercase hex SHA-256 digest, checked against `--pin`.

## Arborescence witnesses (`spine-v1`) and cross-unit ports (`ports-v1`)

- `spine` emits `spine-v1 sha256 mode objective root_id selected_count terminal_count` followed by `w id parent depth terminal name` rows in strictly increasing `id` order (`parent = 0, depth = 0` at the root only, no dead leaves). `verify` validates tree structure, terminal coverage, `--catalog` (`data/rh30.tsv`), `--sources` (`data/sources.tsv`), and re-runs branch-and-bound search to verify exact vertex-count optimality.
- `audit` checks `ports-v1 manifest_sha256` rows (`p consumer producer id view name kind safety levels type_key original_body imported_body`), enforcing `view=cut` (`imported_body = -`, type-only traversal) on prior non-`Core` theorems and `view=keep` elsewhere.
- `signatures` checks 11-column SHA-256 type/signature tables (`--records 1..200000`, `--pin`, optional `--parent` / `--parent-pin`).
- `partition`, `capacity`, `profile`, and `questions` verify [`data/units.tsv`](data/units.tsv), [`data/capacity.tsv`](data/capacity.tsv), [`data/columns.tsv`](data/columns.tsv), and [`data/answers.tsv`](data/answers.tsv) as documented in [`README.md`](README.md).
