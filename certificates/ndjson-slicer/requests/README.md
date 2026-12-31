<!-- SPDX-License-Identifier: MIT -->
<!-- Copyright (c) 2026 Natsuki Yamaguchi ("Copull") | https://copull.ai | https://github.com/copull-ai/proofs -->

# Reconstruct the requests from the comparator

The index files contain positions in Andrew V. Sutherland's
[comparator](https://math.mit.edu/~drew/gln/challenge/comparator.json).
Position `#1` denotes the first string of `theorem_names`. These numbers
are independent of both Lean name IDs and line numbers. Expanding the
indices preserves the exact spelling and order of all 3,858 names.

Start in this directory with `COMPARATOR` set to the absolute filename
of the pinned comparator. Set `OUT` to a fresh working directory.
The commands use Bash, jq, awk and GNU core utilities.

```bash
set -euo pipefail
export LC_ALL=C
printf '%s  %s\n' ed38cb3f4b485b1110c11b77529d609d00f75b31283bc1e75ced2452e8e7b18e "$COMPARATOR" | sha256sum -c -
jq -e '.theorem_names | length == 3858 and (unique | length) == 3858' "$COMPARATOR" >/dev/null
jq -r '.theorem_names[]' "$COMPARATOR" > "$OUT/names"
test "$(wc -l < "$OUT/names")" -eq 3858
for job in challenge solution sixty_four extra19
do
  awk '
    NR==FNR {name[NR]=$0; next}
    $3~/^#/ {k=substr($3,2)+0; if(!(k in name)) exit 1; print $1,$2,name[k]; next}
    {print}
  ' "$OUT/names" "$job.ids" > "$OUT/$job.txt"
done
indices=$PWD
(cd "$OUT" && sha256sum -c "$indices/expanded.sha256")
```

Pass the resulting `challenge.txt` or `solution.txt` to `--plan`. Each
line consists of a zero-based lane, a proof policy and a selector, with
single spaces between fields and LF at the end. Use `0` to keep proofs.
A policy `a:b` allows a selected theorem at input line `r` to become an
obligation if `a < r ≤ b`. The short form `b` has lower endpoint zero.
Line numbers include the metadata line at position one. `@i-j` roots a
lane at declarations on lines `i` through `j`, inclusive. `~0,1` seeds a
lane with every record still uncovered by lanes 0 and 1, then takes
closure. At most one residual lane is allowed. Its base lanes must be uncut.

| Lanes in the two main files | Purpose |
| --- | --- |
| 0–28 | One paired lane per headline theorem. Each includes the comparator names in its challenge cone as additional roots on both sides. |
| 29 | The 19 additional challenge targets and the 314 comparator names in their dependencies. |
| 30 | The closure of everything left out by lanes 0–29, across all four record classes. |
| 31–33 | Solution only. Prefix declarations through line 850,000,000, suffix declarations with original proofs, and the same suffix with the policy `1000000:850000000`. |
| 34 | The closure of all comparator names. |
| 35–63 | The 29 headline theorems with one root each, used to measure single-target cost. |

A prefix by roots may include a different set of records from a literal
file prefix. Check the source digest, plan digest and policy before use.
The extra `sixty_four` file exercises all lane bits. `extra19` uses just
the 19 seeds on lane 34 in a separate plan. `pilot.txt` is an optional
cut test on the first 1,000,000 solution lines. Cut outputs require
`--allow-cuts` and separate evidence for every missing proof.
