# Dependency slices of compact Lean exports

A declaration can be checked in isolation only if the checker can resolve
the references it uses. This tool selects the prerequisites of named roots
and assigns consecutive identifiers to the surviving records. It reads a
compact, LF-terminated stream in export format 3.1.0 twice. The first pass
builds the graph and a selection plan. The second pass reads the source
again and emits the chosen slice or reports what it would emit. For the
[mathematical conditions](#two-operations-on-an-export), distinguish a
projection of the original declarations from a theorem cut that leaves
a proof obligation.

## Reading the 99.74 GB measurement

Start with the [diagnosis and replay instructions](../../docs/SUTHERLAND_CON_RON_VERIFICATION_GUIDE.md)
and the [dated observations](../../docs/OBSERVATIONS.json). The solution
has 1,714,615,667 lines and 2,314,919 declaration records. The
[coverage scan](receipts/coverage-checks.json) found no invalid or
forward table references, unresolved owners or missing required
endpoints among 133,656,784,438 pairs of an explicit edge and an active
lane. The order test concerns table indices. A name's declaration may
occur later.

| Selection | Challenge declarations | Solution declarations | Result of the comparison |
| --- | ---: | ---: | --- |
| [19 names](requests/extra19.ids) outside the 29 main challenge cones, lane 29 | 48,628 | 78,828 | Accepted, 133 justifications including prerequisites |
| Residual records with their prerequisites, lane 30 | 412 | 406 | Accepted, 0 further justifications |

The 19 names are a difference on the **challenge** side. Lane 29 adds 47
challenge declarations and zero solution declarations to the previous
union. Only three of the 406 solution declarations in lane 30 are new.
The two comparisons checked those particular inputs.

A separate [table census](../../docs/SUTHERLAND_CON_RON_VERIFICATION_GUIDE.md#why-the-large-cones-need-a-different-check)
bounds the number of distinct interned terms. The common part of the
unchanged solution cones of ranks 7–29 requires at least 1,133,350,423
applications for 1,073,741,824 slots. Rank 7 alone requires at least
76,424,918 lambdas for 67,108,864 slots. The limits concern the pinned
parser representation. The count of raw expression rows alone cannot
establish either bound or identify which limit a run encountered first.

In the [earlier run ledger](receipts/checker-runs.json),
`reference_challenge_sha256` identifies the common `Challenge.lean` file.
In the dated observations, `challenge_definition_sha256` names that digest,
`challenge_ndjson_sha256` names a specific comparison input and
`challenge_dense_sha256` identifies its densely numbered counterpart.
Renumbering can change bytes while preserving the selected declarations.


## Try one root

Run from the repository root with a file named `export.ndjson` that
contains `Nat.add_comm`. The slicer writes the plan and slice to standard
output and the associated digests to standard error. Keep the output
temporary until the command succeeds and the digests have been checked.

```sh
set -eu
d=$(mktemp -d)
cc -std=c99 -O2 -Wall -Wextra -Werror -pedantic-errors \
  scripts/ndjson_zst_slicer.c -o "$d/cone"
"$d/cone" --root Nat.add_comm < export.ndjson > "$d/plan" 2> "$d/plan.json"
"$d/cone" --summary "$d/plan" 0
"$d/cone" --audit "$d/plan" 0 < export.ndjson
"$d/cone" --slice "$d/plan" 0 < export.ndjson > "$d/slice" 2> "$d/slice.json"
```

For a compressed stream, build the [same entry point](../../scripts/ndjson_zst_slicer.c)
with `-DNDJSON_ZSTD` and link with `-lzstd`. The system library is
optional. Both passes can then read concatenated Zstandard frames directly
from standard input. The digest covers decompressed bytes. Plans and slices
are always written uncompressed. The graph and masks occupy memory during
planning even when the input stays compressed on disk.

Use `--plan REQUESTS` to group multiple roots into numbered lanes.
For example, `0 0 Nat.add_comm` assigns one root to lane zero and a
zero cut retains proofs. Each request ends with a newline.
Explicit cuts require `--allow-cuts`. A cut can replace a theorem by
a declaration with its type and no proof. Every such boundary needs
separate justification before any conclusion about the original proof
can follow. Treat the requests, the original export and the plan as
independently authenticated inputs.

## Read from an index

The [indexed reader](c99/indexed_cone_slicer.c) uses the same
[event checks](c99/cone_replay.h) and plan format as the C99 stream
reader. It can revisit a range of lines, look up individual declarations
and check a candidate slice against the source. Start with a new directory.
The last command checks the emitted slice and writes a boundary ledger.

```sh
set -eu
d=$(mktemp -d)
cc -std=c99 -O2 -Wall -Wextra -Werror -pedantic-errors -DNDJSON_INDEXED \
  scripts/ndjson_zst_slicer.c -o "$d/indexed"
printf '0 0 Nat.add_comm\n' > "$d/request"
"$d/indexed" index export.ndjson "$d/idx" 8
"$d/indexed" plan export.ndjson "$d/idx" "$d/request" "$d/plan" "$d/roots" "$d/counts"
"$d/indexed" emit export.ndjson "$d/idx" "$d/plan" 0 "$d/part" preserve
"$d/indexed" link export.ndjson "$d/idx" "$d/plan" 0 "$d/part" "$d/ledger"
```

The index records line-aligned blocks, here with an 8 MiB target.
`preserve` retains the input order. For independent compressed frames,
also compile with `-DNDJSON_ZSTD` and link with `-lzstd`. Use the resulting
executable as follows, substituting the resulting archive and index in
the commands above. Choose fresh output names on each run.

```sh
"$d/indexed" pack-raw export.ndjson "$d/archive.zst" "$d/frames" 8 3 0
"$d/indexed" verify "$d/archive.zst" "$d/frames"
"$d/indexed" extract "$d/archive.zst" "$d/frames" 1 1
```

Compare the reported digest with the digest of a trusted original.
Both `emit` and `link` require `--allow-cuts` for plans with proof cuts.
A successful link checks that references and boundary signatures match
the original. It leaves the proof behind each cut to a separate check.

## Check coverage without building a new plan

The [one-pass checker](c99/verify_memberships.c) takes an authenticated
plan, the original requests and the plan body's SHA-256. For each
reference, it checks that the target belongs to all lanes that require
it. At the end it checks the binding of each referenced constant by
name. A successful pass establishes the requested inclusion and coverage
under this decoder. The result can include unnecessary records.

The [coverage checks](receipts/coverage-checks.json) and the two
[challenge](receipts/challenge.json) and [solution](receipts/solution.json)
records describe the input files and the comparison. The guide gives
the commands and the distinction between record coverage and acceptance
by a proof checker.

Three comparisons answer different questions.

* The [physical partition](receipts/physical-partition.json) assigns
  1,325,686 declarations to the first 850 million lines of the solution
  and 989,233 to the rest. The second file also carries 158,866 earlier
  declarations. Of these, 111,715 are typed imports whose proof bodies
  must be accounted for separately.
* For `Results.periodRings`, the [byte comparison](receipts/paired-period.json)
  found matching C and Rust slices on both inputs. The comparison used
  dense numbering. A different numbering can move every later identifier
  and change the digest while preserving the dependencies.
* The [checker runs](receipts/checker-runs.json) record the exact input
  and comparison mode for each result. A successful check of a slice
  leaves the unselected declarations outside its scope.

## Two operations on an export

### 1. Restrict the environment and renumber its records

Fix an export, its built-in constants, and a set $T$ of declarations to
check. Direct each edge from a record to a prerequisite. Write
$C_{\rm wire}$ for the least downward-closed set containing $T$ under
explicit references, declaration ownership and mutual families. A
reference to the name of a definition alone does not supply the
definition. Keep the owner and each inductive block with all its
constructors and recursors. The [coverage test](c99/verify_memberships.c)
checks inclusion under its decoder. A closed superset suffices.

The **kernel read set** can be larger. A numeral has no name pointer in
its literal payload, yet the [justification walk](https://github.com/leanprover/con-ron/blob/45af676e734c2abdf6d3178f86bdf945b701b963/crates/con-ron-core/src/arena/needs.rs#L73-L88)
requires `Nat`, `Nat.zero` and `Nat.succ`. A string requires
[seven more support constants](https://github.com/leanprover/con-ron/blob/45af676e734c2abdf6d3178f86bdf945b701b963/crates/con-ron-core/src/arena/core.rs#L2550-L2586).
The checker also reads [dependencies of primitive operations](https://github.com/leanprover/con-ron/blob/45af676e734c2abdf6d3178f86bdf945b701b963/crates/con-ron-core/src/arena/needs.rs#L264-L347)
and projection information. For the argument about typing below, take
$C$ closed under both kinds of dependency, with any fixed ambient
support common to both environments. Wire closure alone establishes
only the claim about serialized records.


For each table $X$, let $C_X$ be its selected **explicit** rows. In dense
order the map on retained rows is

$$
\pi_X(i)=b_X+|\{j\in C_X\mid j<i\}|.
$$

This is a strictly increasing bijection onto the interval of $|C_X|$
integers starting at $b_X$. Names (`in`) and universe levels (`il`) start at
1 and fix their implicit zero entries. Expressions (`ie`) start at 0.
[The parser initializes the expression table empty](https://github.com/leanprover/con-ron/blob/45af676e734c2abdf6d3178f86bdf945b701b963/crates/con-ron-core/src/frontend/export_c.rs#L215-L235),
so expression 0 is a real row. If only expressions 4 and 9 survive, a
reference to expression 9 becomes 1. A de Bruijn index 9 stays 9. Binder
depths, numeric name components, literals, field indices and constructor
ordinals also retain their values. Other output layouts have their own
address conventions.

Equivalently, every occupied address through $\pi_X(i)$ has a unique
preimage at or before $i$. Thus initial segments map to initial segments
in the **selected table order**. This follows by taking the retained
row at the requested rank. The dependency relation on records can be
a partial order, with two unrelated records appearing consecutively.
We therefore check closure on the edges separately.

To see why the projection preserves a judgment, assume well-formed input, unique
bindings and a dependency-complete graph. Preserve the declaration order,
universe parameters, safety information, reduction rules and all payloads
apart from addresses. By induction on earlier table references, decoding
each renamed record gives the original object. For a cross-table reference
use the number of earlier rows of the **target** sort. Treat each mutual
block as one declaration step. The result represents the restriction
$\Sigma|_C$ of the original constant environment up to the address maps.

Under those hypotheses **context strengthening** removes unused global
declarations from a derivation. All lookups needed for typing, universe
checks, strict positivity and definitional equality still resolve to the
same declarations. Conversely, weakening into a well-formed compatible
extension preserves the judgment. Thus the retained judgments agree in
the two environments. This argument concerns elaborated terms. It assumes
the same implicit kernel support, including any primitives read during
reduction. A successful slice check cannot certify the omitted records,
guarantee that the entire input parses, or predict the outcome of a run
with different resource limits.

### 2. Discharge earlier theorems across a boundary

Let $A$ precede $B$. A consumer can carry a signature $h:P$ from $A$
in place of a proof body only if the producer establishes that same
theorem. The cut requires all of the following.

1. Check the original producer, including $P:\mathrm{Prop}$ and a witness
   $p:P$. Preserve the full name, ordered universe parameters and type
   over the same dependencies. Match declaration roles and safety flags.
   A digest pins the input bytes. Type agreement needs its own check.
2. Keep the definitions, inductive blocks, quotient data and opaque
   declarations in the consumer's dependency cone intact, including
   their values where present. Definitions, eliminators and quotient
   rules can affect conversion. An opaque value also has a checking
   obligation even when reduction cannot inspect it.
3. Check the consumer against those signatures. Link every import to
   its checked producer in a well-founded order. Carry the producers'
   transitive axiom dependencies through the links and enforce the
   original axiom policy on the combined derivation.

In sequent form, write $\Gamma$ for the imported theorem signatures
and $\Sigma_0$ for the shared, checked context. Given
$\Sigma_A\vdash\Gamma$ and $\Sigma_0,\Gamma\vdash B$, with
$\Sigma_0$ a compatible restriction of $\Sigma_A$, substitute the
checked proofs for the imports to obtain $\Sigma_A\vdash B$. The
[cut theorem](proof/ExportConeSlicerCore.lean#L210-L222) abstracts the
signature and the local soundness rule. It requires the caller to supply
both. Cyclic promises cannot discharge one another.

**Proof irrelevance** makes two proofs of definitionally equal propositions
definitionally equal. It supplies neither a proof nor its provenance.
Lean 4.37.1 [checks the proposition and the witness](https://github.com/leanprover/lean4/blob/v4.37.1/src/kernel/environment.cpp#L196-L213).
Its [conversion test](https://github.com/leanprover/lean4/blob/v4.37.1/src/kernel/type_checker.cpp#L904-L913)
compares the types of proofs. Its [delta rule](https://github.com/leanprover/lean4/blob/v4.37.1/src/kernel/type_checker.cpp#L541-L570)
can consult a [theorem value](https://github.com/leanprover/lean4/blob/v4.37.1/src/kernel/declaration.h#L447-L449).
The [pinned external checker](https://github.com/leanprover/con-ron/blob/45af676e734c2abdf6d3178f86bdf945b701b963/crates/con-ron-core/src/arena/decl_check.rs#L3059-L3152)
checks the proposition and witness, then installs `ThmInfo` with just the
statement. It checks an opaque witness without requiring a proposition
and installs `AxiomInfo` internally. This gives no permission to omit
that witness from the input.

There are two distinct ways to supply the boundary evidence.

* For a typed export, the [comparison rule](https://github.com/leanprover/con-ron/blob/45af676e734c2abdf6d3178f86bdf945b701b963/crates/con-ron-core/src/arena/justify.rs#L1-L22)
  checks the solution and requires matching names, statements and
  dependencies of the types, allowing the specified renaming of universe
  parameters. The slicer's `link` command checks correspondence with the
  source. Logical discharge requires the checker results as well.
* For native modules, Lean can [write three views](https://github.com/leanprover/lean4/blob/v4.37.1/src/Lean/Environment.lean#L2279-L2287)
  with `saveModuleDataParts`. The exported, server and private parts
  describe one module. A [view check](https://github.com/leanprover/con-ron/blob/45af676e734c2abdf6d3178f86bdf945b701b963/crates/con-ron-core/src/frontend/olean/module.rs#L162-L184)
  relates a hidden public signature to its private declaration.
  `con-ron --verified --olean --modular` checks the acyclic import graph
  and each module in its visible context on one fixed snapshot. The
  [composition theorem](https://github.com/leanprover/con-ron/blob/45af676e734c2abdf6d3178f86bdf945b701b963/proof/ConRon/MainTheorem/Stages.lean#L2214-L2254)
  yields models agreeing on visible constants under its stated premises.
  A comparison additionally needs the [challenge and solution checks](https://github.com/leanprover/con-ron/blob/45af676e734c2abdf6d3178f86bdf945b701b963/proof/ConRon/MainTheorem/Stages.lean#L2260-L2332).
  Relating a constructed module to a different export requires a separate
  source correspondence check.

The comparator for these data permits `propext`, `Classical.choice` and
`Quot.sound`. The [axiom collector](https://github.com/leanprover/lean4/blob/v4.37.1/src/Lean/Util/CollectAxioms.lean#L50-L68)
follows values as well as types. Keep an account of the original proof
bodies even when the consumer sees only statements. A challenge value
using `sorryAx` can create a comparison obligation. A bare declaration of
that name [installs no proof](https://github.com/leanprover/con-ron/blob/45af676e734c2abdf6d3178f86bdf945b701b963/crates/con-ron-core/src/arena/check_decl.rs#L553-L586).
The checker's reserved-name rules and the comparator's permitted axioms
have different purposes.

For example, on the [first 100,000 solution rows](receipts/whole-export.json)
with a synthetic last declaration, `con-ron --verified`
accepted `True.intro : True`. It rejected a theorem declaring
`0 : Nat` and a purported proof `True.intro : False`. A fresh axiom
for `True` alone produced a decline. Comparison with a checked provider
of the same name and type succeeded. Changing the requested type or
supplying the invalid provider caused rejection.

The slicer prepares inputs. The unmodified checkers shipped with
[Lean 4.37.1](https://github.com/leanprover/lean4/blob/v4.37.1/src/CMakeLists.txt#L1093-L1097),
`con-leche` and [`con-ron`](https://github.com/leanprover/lean4/blob/v4.37.1/src/CMakeLists.txt#L1131-L1136),
decide the reported checks on the specified inputs. The slicer is
provided **AS IS** under the [MIT license](../../LICENSES/MIT.txt).
It makes no warranty about the intended mathematical interpretation
of the definitions submitted for checking.

## What the proof checks

1. [Least closed set](proof/ExportConeSlicerCore.lean#L61).
   Following prerequisite edges gives the least closed set containing
   the roots of the given graph.
2. [Dense numbering](proof/ExportConeSlicerCore.lean#L169).
   Counts of earlier retained records give the order-preserving
   bijection. A [missing endpoint](proof/ExportConeSlicerCore.lean#L104)
   can have a plausible count without a valid address.
3. [Word trajectories](proof/ExportConeSlicerCore.lean#L667).
   The transition checks a row, an expression, an edge or the final
   counts. The state is $(e+1)2^{32}+s$, where $s$ counts retained rows
   and $e$ counts retained expressions. Zero records a permanent error.
4. [Acceptance](proof/ExportConeSlicerCore.lean#L981).
   The event theorem assumes each wire prerequisite precedes its user
   ($j<i$) and there are fewer than $2^{32}$ rows. The complete
   canonical event trace succeeds exactly when the selected rows are
   closed and the selected expression count is below $2^{30}$.
   This bound is a rule of this transition. An external checker's
   capacity can depend on the numbers of distinct interned terms of
   each constructor.
5. [Composition](proof/ExportConeSlicerCore.lean#L1021).
   The proof takes coverage, successful stream checks, actual local
   acceptance and a rule relating each replay to validity as inputs.
   Supplying the premises requires evidence about the particular run.

The [state counts](receipts/state-counts.json) concern arbitrary sequences
of events at a known total. At total three, ten live words and the error
word give 11 observable states. The empty sequence and the possible
nonempty sequences induce 37 different functions on those states. This
count excludes the graph and the parser.

The [C99 host](c99/ndjson_cone_slicer.c) calls the
[Lean-generated transition](c99/export_cone_slicer_kernel.c) on the
stream. The [Rust host](rust/check_and_slice.rs) calls the
[allocation-free Rust implementation](rust/export_cone_slicer.rs).
The host implementations handle parsing, ownership, selecting roots,
constructing events, I/O and hashing. Those steps and external kernel
runs have their own tests and trust assumptions.

## Reproduce the comparison

Run [`./scripts/test_cone.sh`](../../scripts/test_cone.sh) with a C99
compiler and Rust. It requires no download. The
[C99 reference program](c99/export_cone_slicer_cert.c) exercises 155,296
word vectors and 134,217,728 traces on ordered six-vertex graphs. The
script feeds the vectors to Rust and checks that the two stream hosts
exchange plans, produce the same slice and reject malformed input.
The [generic vector checker](rust/word_parity.rs) also tests missing and extra rows.
Use `--zstd` with the Zstandard development files and command-line tool
to test multiple frames and truncation.

[Request lists](requests/README.md) identify roots by their positions in
a pinned comparator. Reconstruct the lists and check their digests before
running a multi-lane comparison. The source exports are separate inputs.

## Inspect the compiled transitions

On x86-64 Linux, [the optional IR check](../../scripts/check_cone_ir.sh)
uses Clang 23.1.1 and Rust 1.98.0 to emit optimized LLVM IR. Set `CLANG`,
`RUSTC` or `Z3` to select a local executable. Run from the repository root
with a new output directory to keep the IR, solver queries and results.

```sh
./scripts/check_cone_ir.sh --out comparison
```

The [query generator](rust/verify_scalar_ir.rs) translates the supported
scalar instructions to bit-vector expressions. The solver checks whether
the two functions can disagree with each other or with an independent
model on any of the $2^{448}$ tuples of seven words. It also checks for
undefined operations. A changed bound produces a counterexample and an
unsupported instruction stops translation. These results depend on the
translation and solver. They cover the specified IR functions and leave
machine code, stream parsing and event construction outside the comparison.

See the [verification guide](../../docs/SUTHERLAND_CON_RON_VERIFICATION_GUIDE.md),
[run records](receipts/whole-export.json) and
[Lean source record](receipts/originals.json). The files in this directory
are available under the [MIT license](../../LICENSES/MIT.txt).
