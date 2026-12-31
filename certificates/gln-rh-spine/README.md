# Thirty-theorem dependency spine extractor and Mellin residue clearance

This folder pairs an MIT-licensed ISO C99 Steiner-arborescence extractor and
query-separation tool ([`ndjson_spine_extractor.c`](c99/ndjson_spine_extractor.c),
[`RH30.md`](RH30.md), [`FORMAT.md`](FORMAT.md)) with a zero-import, zero-axiom
Lean 4.36.0 arithmetic core ([`MellinResidueClearanceCore.lean`](proof/MellinResidueClearanceCore.lean))
and matching C99 checker ([`mellin_residue_cert.c`](c99/mellin_residue_cert.c))
for the conditional Mellin residue clearance threshold at node 25 of [`RH30.md`](RH30.md).

## 1. Minimum 30-theorem spine and 8-query separation

* **Unique 30-vertex proof-value spine (`forced=1`).** On the compact `Sol028`
  proof-value slice (`1,153` vertices, `3,384` edges) in [`data/rh.tsv`](data/rh.tsv)
  and [`data/rh30.tsv`](data/rh30.tsv), tracing `GaussianFoundations.Main.riemann`
  to the 18 fixed terminal obligations yields a unique minimum arborescence of
  30 vertices and 29 edges across six topological layers.
* **Exact 8-query boundary separation.** Across the 154 distinct 29-bit
  statement-reachability masks on the 29 `Challenge.lean` roots, seven fixed
  boundary queries cannot separate all 28 distinguishable root classes; eight
  queries achieve complete separation (`24` optimal query tuples in
  [`data/query-names.tsv`](data/query-names.tsv)).

## 2. Sharp Mellin residue clearance margin (`M1`–`M7`)

At a fixed character and point where $R = -n$ ($n \in \mathbb{N}$) and
$E = U - M R$ with $|E| \le e$, $|U| \le p$ and $0 < m \le M$, the inequality
$e + p < m$ forces $n = 0$ (whereas $e + p = m$ admits $n = 1$). The generated
scalar update [`l_Mellin_push`](c99/mellin_residue_scalar.c) evaluates
$\min(s + a b, 2^{32})$ without overflow or division across all 64-bit inputs.
All upstream analytic continuation and pole-clearing steps are explicit
hypotheses; no unconditional proof of the Riemann Hypothesis is claimed.

## 3. Reproduce the checks

```sh
d=$(mktemp -d)
cc -std=c99 -O2 -Wall -Wextra -Werror -pedantic-errors \
  certificates/gln-rh-spine/c99/mellin_residue_cert.c -o "$d/mellin"
"$d/mellin" --self-test
"$d/mellin" --integer < certificates/gln-rh-spine/examples/strict.txt
"$d/mellin" --check < certificates/gln-rh-spine/examples/lower-bound.txt
cc -std=c99 -D_XOPEN_SOURCE=700 -O2 -Wall -Wextra -Werror -pedantic-errors \
  certificates/gln-rh-spine/c99/ndjson_spine_extractor.c -o "$d/spine"
cc -std=c99 -D_XOPEN_SOURCE=700 -O2 -Wall -Wextra -Werror -pedantic-errors \
  certificates/gln-rh-spine/c99/tests/test_spine.c -o "$d/test_spine"
mkdir -p "$d/run/.test-output"
cp -r certificates/gln-rh-spine/data certificates/gln-rh-spine/tests "$d/run/"
(cd "$d/run" && "$d/test_spine")
./scripts/recheck.sh --strict-lexical --elegance certificates/gln-rh-spine
```

`MellinResidueClearanceCore.lean` and `mellin_residue_cert.c` carry
[`LicenseRef-NatsukiYamaguchi-Academic-NC-1.0`](../../LICENSES/LicenseRef-NatsukiYamaguchi-Academic-NC-1.0.txt).
`ndjson_spine_extractor.c`, `c99/tests/test_spine.c`, `mellin_residue_scalar.c`, the
TSV tables and documentation carry [MIT](../../LICENSES/MIT.txt).

Natsuki Yamaguchi · [Copull](https://copull.ai) · [Proof repository](https://github.com/copull-ai/proofs)
