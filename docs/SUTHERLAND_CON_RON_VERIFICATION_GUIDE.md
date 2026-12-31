<!-- SPDX-License-Identifier: MIT -->
<!-- Copyright (c) 2026 Natsuki Yamaguchi ("Copull") | https://copull.ai | https://github.com/copull-ai/proofs -->

# Replaying the GLN exports with con-ron

**A guide for Andrew V. Sutherland and independent verifiers**

Natsuki Yamaguchi · [Copull](https://copull.ai) · [Source and certificates](https://github.com/copull-ai/proofs)

[A small check](#a-fully-checked-small-example) · [Two operations](#two-operations-on-the-checked-environment) · [Proof](#the-mathematical-contract) · [Builds](#reproduce-the-arithmetic-checks) · [Coverage](#the-31-lane-cover) · [Results](#record-of-the-independent-checks) · [Prefix](#replay-the-literal-prefix) · [Native replay](#replay-contract-for-native-consumers)

## Executive overview

Andrew V. Sutherland's [verification record at MIT](https://math.mit.edu/~drew/gln/)
records six passes and two checks without a verdict, the `con-ron`
solution check and its comparison with the challenge, both with
Lean 4.37.0-rc2. The solution export for
[the pinned library](https://github.com/constantterm/gln/tree/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474)
contains **99,741,333,546 bytes in 1,714,615,667 lines**. The check of
that file and its comparison with the challenge encountered a capacity
limit. A capacity decline leaves the mathematical question open.

The practical question is which records must accompany a theorem when
its proof is checked elsewhere. A selected declaration needs its type,
its proof or computational body, the components of each expression and
the declarations that give the constants their meaning. This package
constructs such selections from the compressed exports. It allows a reader
to inspect small examples, account for **2,314,919 solution declaration
records** and **3,858 requested theorems**, and identify precisely where
a single ordinary NDJSON check ceases to be possible.

### Diagnosis of the 99.74 GB solution

| What we measured | Observation | Consequence |
| --- | --- | --- |
| Record order and references | 1,714,615,667 lines, 2,314,919 declaration records, 3,547,353,573 wire references | **0** invalid or forward table references and **0** unresolved declaration owners in this scan |
| Dependence of each selection | 133,656,784,438 required pairs of an explicit edge and an active lane | **0** missing required endpoints. The 31 coverage lanes include every source record. |
| Targets omitted by the 29 headline cones on the challenge side | 19 of 3,858. Their closure in lane 29 includes 48,628 challenge and 78,828 solution declarations. | Solution and comparison accepted. The comparison justified **133** obligations, including shared dependencies. |
| Residual closure, lane 30 | 412 challenge and 406 solution declarations, including prerequisites | Solution and comparison accepted, 0 further obligations. Only **3** solution declarations were absent before closing the residual. |
| Common applications of single-root solution cones 7–29 | At least **1,133,350,423** distinct nodes for $2^{30}=1,073,741,824$ slots | **59,608,599** over capacity even for one root |
| Lambda abstractions in rank 7 alone | At least **76,424,918** distinct nodes for $2^{26}=67,108,864$ slots | **9,316,054** over capacity |
| Lambda abstractions in the whole solution | At least **80,141,359** distinct nodes for the same narrow table | **13,032,495** over capacity |

The 19 extra roots are a **challenge-side** difference. Adding lane 29
brings 47 more challenge declarations and no new solution declarations.
The residual seeds are the final 14 challenge rows and the final 11
solution rows. The latter contain `Nat.lor`, `String.mk._proof_1`
and `String.mk`. Closing those three declarations brings in 403 shared
prerequisites. On the challenge side `Nat.xor` is also new, giving
4 new declarations and 408 shared ones. These distinctions explain
why a residual comprising 787 source bytes needs a much larger check.

More physical memory cannot enlarge a field in a 32-bit handle. The
last three rows are independent lower bounds on the pinned representation.
They do not identify which table filled first in the original run.

For planning, the largest of the first six cones has 75,613,898 expression
**rows**, 7.04% of $2^{30}$. The literal prefix and the later segment
with typed imports have 837,812,422 and 886,115,519 rows, respectively
78.03% and 82.53% of that same reference value. These percentages
measure the slicer's budget. They do not measure live slots, the
narrow tables, or peak memory. The [checker records](#record-of-the-independent-checks)
give actual verdicts, including the distinction between an original
proof and a consumer with outstanding imports.

**The two data sets passed a compositional check.** The unmodified
`con-ron` from Lean 4.37.1 accepted the individual checks covering
all **2,314,919 solution declarations**. We matched the **3,858 requested
theorems** to their producers, including all **516 direct holes** in
the challenge. All **111,715 temporary theorem statements** used at
the split were answered by checked theorems. See [the recorded result
and its assumptions](#the-composed-result).

This is a new experiment with a different representation. The
[original MIT record](https://math.mit.edu/~drew/gln/) still describes
two declines. We used one literal NDJSON prefix and separately
authenticated module views. Correct translation of data and agreement
of every imported view with its checked producer are essential.

**Choose a starting point.** For a short run using only the challenge,
start with [a 62,276-byte check](#a-fully-checked-small-example).
With both compressed files, recover the [31 selections](#the-31-lane-cover),
check [one paired cone](#check-a-real-paired-cone), or reproduce
[the two suffix streams byte for byte](#compare-the-two-typed-suffix-streams-without-storing-either-file).
A full native replay additionally requires the [module data and their
correspondence to the sources](#replay-contract-for-native-consumers).
Neither portable reader writes native modules. Before preparing
those views, [check the cost of copying repeated files](#plan-disk-space-before-copying-data).
The reference layout has about 74.14 GB of distinct contents.

**Separate selections can be parsed and checked in parallel.** In the
[pinned driver](https://github.com/leanprover/con-ron/blob/45af676e734c2abdf6d3178f86bdf945b701b963/crates/con-ron-core/src/driver/check_main.rs#L445-L524)
one process reads and prepares its NDJSON source before launching
declaration checks. Raising `--jobs` increases the checking parallelism
inside that process. Independent selections allow several parsers to
work at once, on different cores or different hosts, each with a separate
arena. Larger cones can be divided at checked module boundaries. The
[parallel procedure](#parallel-work-on-cores-and-hosts) explains how to
bind the resulting records to the same input.

An independent check can begin with `Nat.add_comm`. Its slice has 37
declarations, occupies 62,276 bytes, and was accepted by the unmodified
checker supplied with Lean 4.37.1. The commands below need no local build
of the GLN library. The source remains compressed. Only a selected
output, or a pair for comparison, needs to be available as seekable files.

### What the numbers mean

| Evidence | What it establishes |
| --- | --- |
| Exact source, request and plan digests | The identities of the input bytes and selection used in this experiment, when compared with an independently obtained reference. |
| A complete replay and its final packed word | Reference order, membership, dense indices and the selected expression budget, subject to the decoding described below. |
| Coverage across lanes | Every original record or requested name has a witness in the union. An overlap is counted once. |
| A successful verified check | Acceptance of the specified export under the checker's rules and assumptions. A comparison also needs the specified challenge and solution in that order. |

The distinction matters here. An export can be well formed and faithfully
renumbered while containing a false declaration. It can also be perfectly
valid and too large for a particular representation.

## Why the large cones need a different check

The checker in [Lean 4.37.1](https://github.com/leanprover/lean4/blob/v4.37.1/src/CMakeLists.txt#L1134-L1135)
is pinned to [con-ron revision `45af676e`](https://github.com/leanprover/con-ron/tree/45af676e734c2abdf6d3178f86bdf945b701b963).
MIT reports `v4.37.0-rc2` for the initial attempt. Three facts govern
the experiment.

1. The slicer imposes a **strict** bound of `2^30` on the number of
   selected expression *rows*. Equality already fails. This policy makes
   the arithmetic bound explicit and reproducible.
2. The checker's [handle layout](https://github.com/leanprover/con-ron/blob/45af676e734c2abdf6d3178f86bdf945b701b963/crates/con-ron-core/src/arena/handle.rs#L89-L102)
   and [constructor tables](https://github.com/leanprover/con-ron/blob/45af676e734c2abdf6d3178f86bdf945b701b963/crates/con-ron-core/src/arena/store.rs#L2742-L2755)
   provide `2^30 = 1,073,741,824` slots for applications and `2^26 =
   67,108,864` for each narrow constructor per tier. The
   [parser](https://github.com/leanprover/con-ron/blob/45af676e734c2abdf6d3178f86bdf945b701b963/crates/con-ron-core/src/frontend/export_c.rs#L530-L659)
   interns expression nodes in the persistent store. Structurally equal
   nodes can share a slot. The two sides of a comparison can also share.
   A raw row total alone settles neither acceptance nor exhaustion.
3. A separate structural census gives a decisive lower bound for these
   **particular** proof-preserving selections. The intersection of the
   23 single-root solution cones numbered 7–29 contains 1,229,391,490
   expression records, including 1,133,350,424 applications. At least
   **1,133,350,423** applications are distinguishable, exceeding the wide
   table by **59,608,599**. The census assigns a deterministic value to
   each node from its constructor, decoded payload and child values.
   Binder names, binder information and the `nondep` flag are ignored.
   Equal interned nodes must have equal values, by induction over their
   children. A collision can only weaken this lower bound. The one
   unresolved pair need not be a duplicate. A second test compares
   [normalized keys in all three tables](#count-distinct-application-and-lambda-nodes).
   It distinguishes **all 1,133,350,424** common applications, raising
   the measured excess by one to **59,608,600**.

There is also a separate narrow-table obstruction. Applying the same
test to the types and bodies of lambdas gives **80,141,359** distinct
values on the complete solution and **76,424,918** on
`Results.section_conjecture_theorem`. These exceed the narrow capacity
by 13,032,495 and 9,316,054 respectively. Neither bound predicts which
constructor reaches capacity first. The measurements and their scopes
are recorded in `receipts/coverage-checks.json`.

Every closed selection retaining any one of these 23 proofs contains
that common subgraph. Grouping more complete cones together therefore
cannot fit the fixed persistent table. The first six single-root cones
pass the row budget and have individual checker records. A
different representation, a separately justified proof cut or a
different proof changes the premises of the bound.

## Two operations on the checked environment

The first operation changes the representation of a closed context. The
second changes which proofs a checker sees at once. They have different
proof obligations. Denote the fixed kernel rules and primitive meanings
by $K$, the ordered global environment by $\Sigma$, and the targets by $T$.

### A. Projection followed by context strengthening

Begin with $T$ and take the least set $C$ containing every required row.
Follow every typed wire, bind each constant or projection to its owner
and keep mutual families together. In particular a declaration for an
inductive block carries its type formers, constructors, recursors and
rules. An expression can precede the *declaration* of a name it uses.
The numeric link to the **name row** must already be valid. The owner
link is resolved separately. Treating every such link as an earlier
declaration would be unsound. A larger closed set suffices as well.

For table $q$, let $C_q$ be the selected explicit IDs and let $b_q$ be
1 for names and levels, 0 for expressions. The dense projection is

$$
\pi_q:C_q\simeq\{b_q,\ldots,b_q+|C_q|-1\},
\qquad \pi_q(i)=b_q+|\{j\in C_q:j<i\}|.
$$

The empty interval has no elements. Extend the first two maps by fixing
their implicit zero. Expression zero is a **real node**. This changes
only addresses. A de Bruijn index counts enclosing binders. A projection
index chooses a field. Constructor ordinals, binder depths, literals
and the order of level parameters are data. Applying $\pi$ to any of
them can change the term. In particular `bvar 0` still denotes the
innermost binder even if expression 0 disappears.

To see why this is enough at the wire layer, decode retained rows in
their original order. Each earlier reference now addresses the unique
copy of its old target. The constructor and its non-reference fields
are unchanged. Induction therefore gives the same decoded names, levels
and expressions. Linking the same owners and complete blocks recovers
the same exported declaration data as the restriction of $\Sigma$,
up to sharing and storage addresses. This argument assumes a faithful
decoder and complete identification of reference fields. The Lean proof
below establishes the abstract order and closure facts used in it.

**The kernel can read more than the explicit wires.** For example,
the [literal rule](https://github.com/leanprover/con-ron/blob/45af676e734c2abdf6d3178f86bdf945b701b963/crates/con-ron-core/src/arena/needs.rs#L73-L88)
of the pinned justification procedure reads `Nat`, `Nat.zero` and
`Nat.succ` for a numeral. A string also needs `String`, `String.ofList`,
`List`, `List.nil`, `List.cons`, `Char` and `Char.ofNat`. Those names need no explicit pointers in the literal row. Preserve the relevant primitive
[operation dependencies](https://github.com/leanprover/con-ron/blob/45af676e734c2abdf6d3178f86bdf945b701b963/crates/con-ron-core/src/arena/needs.rs#L264-L347)
and [projection tables](https://github.com/leanprover/con-ron/blob/45af676e734c2abdf6d3178f86bdf945b701b963/crates/con-ron-core/src/arena/needs.rs#L356-L402)
as well.

An additional pass found 1,244 numeral rows and 127 string rows on the
challenge, and 21,731 and 519 respectively on the solution. In every
lane with a literal, the corresponding bindings were present. Removing
each required binding in turn from a test mask triggered all 13 expected
failures on each file. We also checked the additional names for the
15 natural number operations tabulated in `docs/OBSERVATIONS.json`.
These tests check the presence of the names. The checker still has to
validate their definitions and the projection tables.

Now assume well-formed compatible environments, the same $K$, and
agreement at every lookup needed for the retained judgments, including
these implicit dependencies, safety flags and complete inductive blocks.
Under these hypotheses, strengthening restricts a derivation to the
smaller environment. Its lookup steps still succeed with the same
types, reductions and universe parameters. Conversely, weakening
lifts that derivation to a compatible extension with no redefinition.
This applies to typing and definitional equality of the retained terms.
Keeping the entire inductive block is essential for the
[positivity and universe checks](https://github.com/leanprover/lean4/blob/v4.37.1/src/kernel/inductive.cpp#L424-L475).
This statement concerns kernel judgments. Elaboration, acceptance of
unrelated declarations, available memory and the outcome of a particular
whole-file run all require separate evidence.

### B. A typed logical cut at a theorem

Suppose $A$ is a checked earlier segment and $B$ contains later
declarations. Let $D$ keep all the earlier data those declarations
read, except for the theorem witnesses explicitly put behind the
interface $\Gamma$. In particular preserve definitions, inductive
blocks and their computation rules, quotient records and **opaque
witnesses**. Preserve all type and value data in these records up to
the address conversion above. An opaque declaration need not assert
a proposition.

For each cut name $h$, the producer must have checked an actual proof
$p_h:P_h$ with $P_h:\mathrm{Prop}$. Match the full name, ordered universe
telescope, instantiated type, safety and original provenance in the
same context. The wire ledger uses the original ordered parameters.
The checker's [comparison of constant signatures](https://github.com/leanprover/con-ron/blob/45af676e734c2abdf6d3178f86bdf945b701b963/crates/con-ron-core/src/arena/justify.rs#L246-L276)
can account for a consistent positional renaming of universe parameters.
Checking a hash establishes a link to bytes under the digest assumption.
It cannot by itself discharge a proposition.

With those matches, checked producers, a valid local consumer judgment
and an acyclic order of discharge, the logical rule is

$$
\frac{K\vdash A\ \mathrm{valid}\qquad
      A\vdash \vec p:\Gamma\qquad K,D,\Gamma\vdash B\ \mathrm{valid}}
     {K\vdash A\mathbin{\Vert} B\ \mathrm{valid}} .
$$

Here $\Vert$ denotes ordered concatenation.
Substitute the checked witnesses in dependency order. For proofs of
definitionally equal propositions, Lean's
[proof irrelevance rule](https://github.com/leanprover/lean4/blob/v4.37.1/src/kernel/type_checker.cpp#L904-L913)
makes the witnesses definitionally equal. It supplies **no witness**
and says nothing about which axioms a particular proof uses.

There is a stronger implementation fact for **this checker**.
[`check_thm_val` and `check_opaque_val`](https://github.com/leanprover/con-ron/blob/45af676e734c2abdf6d3178f86bdf945b701b963/crates/con-ron-core/src/arena/decl_check.rs#L3059-L3152)
first validate their witnesses. The theorem check requires a proposition
and installs a statement-only `ThmInfo`. The opaque check has no such
proposition requirement and installs an `AxiomInfo` after validation.
That internal representation gives no license to omit an opaque witness
from its producing declaration. In Lean's C++ kernel
[delta eligibility](https://github.com/leanprover/lean4/blob/v4.37.1/src/kernel/type_checker.cpp#L541-L570)
uses [`has_value`](https://github.com/leanprover/lean4/blob/v4.37.1/src/kernel/declaration.h#L447-L449),
which includes theorems and definitions by default. A universal claim
that Lean never unfolds a theorem would therefore be incorrect.

Restore every producer's transitive axiom dependencies when composing
the result. This comparator permits `propext`, `Classical.choice` and
`Quot.sound`. A declaration of `sorryAx` alone installs nothing under
[the solution rule](https://github.com/leanprover/con-ron/blob/45af676e734c2abdf6d3178f86bdf945b701b963/crates/con-ron-core/src/arena/check_decl.rs#L553-L586).
A solution cannot use it to prove an obligation. A challenge hole
demands justification. Keep that distinction even when a type is
unchanged. Check for unexpected or disallowed dependencies on the
original union, including proofs behind interfaces.

A typed NDJSON obligation needs a verified provider. For native modules,
use a **single stable set** of public, server and private files. Check
the graph, every private producer, the import refinements and the
comparison in that same snapshot. The
[module controls](#testing-a-fixed-set-of-module-files) show why a
consumer checked alone cannot establish that its imports are valid.

### Testing the distinction

Seven controls append a small declaration to an authentic 100,000-line
prefix. Each resulting input has 1,695 declarations. The tests use
`con-ron --verified` in standalone or comparison mode.

| Test | Result | Exit |
| --- | --- | ---: |
| `True.intro` proves `True` | Accepted | 0 |
| A theorem with value 0 of type `Nat` | Type is not a proposition | 1 |
| `True.intro` offered for `False` | Wrong witness | 1 |
| An extra axiom of type `True` on the solution side | Declined | 2 |
| The same obligation on the challenge side with a checked proof | One justification | 0 |
| An obligation with a different type | Unmatched signature | 1 |
| A matching claim backed by a bad proof | Invalid provider | 1 |

The MIT license provides the software **AS IS**. This package reorganizes
data and records evidence. The unmodified `con-ron` and, for the inputs
where separately recorded, `con-leche` decide their own kernel checks.
No warranty is made about the mathematical interpretation of a GLN
definition or whether any finite machine can complete a particular run.

## The mathematical contract

All theorem names below are in `ConeReplay` in
`proof/ExportConeSlicerCore.lean`. The file is independent of the GLN
sources. It uses Lean **4.36.0** with **zero explicit imports, zero axiom
dependencies, zero unfinished proofs and zero warnings**. Lean's implicit
prelude remains available. The empty axiom ledger covers all 135 module
constants, including automatically generated ones. The independent
export check used `permitted_axioms = []`. These numbers concern the
slicing proof. The supplied GLN comparator has its own axiom policy.

### Closure and the sharp boundary (M1 and M2)

Write $u \to v$ when record $u$ needs $v$. A set $S$ is closed when
$u\in S$ and $u\to v$ imply $v\in S$. Theorem `closure_iff_all_paths`
extends this one-step property to paths of every finite length. In the
reverse direction, take a path of length one. Thus `least_dependency_cone`
identifies the smallest closed set containing any given roots, including
the roots themselves. `combine_lanes` shows that taking a union of roots
commutes with forming their cones. These facts apply to arbitrary vertex
types, even when a name is bound by a later declaration.

An integer prefix count exists at every slot. An address exists exactly
at a retained slot. For example, take the edge $1\to0$ and keep only 1.
Both prefix counts are zero. Substituting the count for the missing
address would silently turn the edge into a self-reference.
`one_missing_reference` gives the two-record example and
`closed_iff_no_dangling` proves the exact criterion, with `none` for
the missing address. This is why the implementation looks up a bit as
well as a number.

Before formalizing this criterion we checked two Boolean encodings.
Keeping only the source of the two-record example gives a satisfying
assignment. For every choice of edges pointing to earlier vertices and
every closed selection on six vertices, we asked for an edge violating
the rank bounds. The resulting 182-variable, 723-clause formula was
unsatisfiable. Independent propagation replay confirmed the 209 derived
clauses, ending in the empty clause. These finite checks complement the
proof for arbitrary size.

### Dense order and checking a cover (M3 and M4)

For a finite interval $0\le u<n$, set
$\mathrm{rank}_S(u)=|\{w\in S:w<u\}|$. Its difference at a step
is exactly the membership bit. From `rank_strict`, `rank_injective` and
`no_skipped_ordinal`, the theorem `dense_ordinal_bijection` follows.
At any natural origin $b$ the survivors map bijectively and in order to
$[b,b+|S|)$. For retained edges with $v<u$, `ordered_reference` gives

$$
 b+\mathrm{rank}_S(v)<b+\mathrm{rank}_S(u)<b+|S|.
$$

Apply the rank separately in each address space. The serialized names
(`in`) and universe levels (`il`) begin at 1. Their implicit zero entries
mean the anonymous name and level zero. Expressions (`ie`) begin at 0,
where the first expression is an ordinary selectable record. For an
edge between different tables, `typed_lookup` bounds the target by the
number of *earlier targets of its own sort*. Comparing an expression ID
directly with a name ID would have no such meaning.

`checked_cone_cover` proves a local-to-global implication by induction
in dependency order. Each vertex needs a covering part, each part must
be closed, under budget and accepted, and the local checker rule must
derive validity from the validity of the prerequisites. Overlap is
harmless. `residual_lane_completes_replay` supplies a last lane rooted at
unmarked vertices. Every positive mark needs a witness. Missing a mark
can only add work. The choice of 31 lanes is a measured instance of
this general rule.

`discharge_theorem_cuts` permits a second kind of edge. The omitted
prerequisite must be an **earlier theorem** whose checked original
signature agrees with the interface used in the consumer. Instantiate
the signature with the full name, ordered universe parameters and type
under the same retained definitions. A digest or an identifier alone
does not supply the equality. The proof transports the earlier result
along that equality. One must still check the producer and consumer
under a sound local rule, and exclude circular justification. Definitions,
opaque values, quotient declarations and inductive families retain their
original computational content. The theorem does not instruct a checker
to trust a new axiom.

### The word transition and the end-to-end equivalence (M5–M7)

The executable function `exportConeStepKernel(w,m,k,d,s,t,e)` takes seven
unsigned 64-bit words. The total selected row count $t$ is known before
replay. At a prefix, let $s$ be the number of retained rows and $e$ the
number of retained expressions. Two pairs of base-65,536 digits encode

$$
 w=65536(65536(e+1))+s,\qquad
 0\le e\le s\le t<2^{32},\quad e<2^{30}.
$$

The initial word is `4294967296`. The bias reserves zero for a permanent
failure. The kernel checks the incoming encoding, the inequalities and
$m\in\{0,1\}$. It then checks a single event.

| Kind $k$ | Meaning of $d$ and further conditions | Change in $(s,e)$ |
| --- | --- | --- |
| 0 | Ordinary row, $d=s$ | $(m,0)$ |
| 1 | Expression row, $d=s$ | $(m,m)$ |
| 2 | Dependency of a kept row, $m=1$ and $d<s<t$ | $(0,0)$ |
| 3 | End, $m=1$, $d=e$ and $s=t$ | $(0,0)$ |

Every unrecognized event, failed check or out-of-range update returns
zero. A skipped row still emits a row event. Edges of a kept row precede
its event. The end event binds both totals. Selection and event tags are
checked inputs. Only the two counters persist in the word.

* **M5.** `transition_equation` unfolds the unboxed arithmetic by
  definitional equality. The Lean word code uses addition, multiplication,
  strict comparison and constants. A compiler may reduce multiplication
  by a power of two to a shift.
* **M6.** `word_pair_exact` and `proposed_counts` exclude wrap on the
  guarded paths. `exact_transition` and `transition_iff` characterize
  the scalar result. `all_word_trajectories` covers every starting word
  and every finite event list. `error_is_absorbing` and `latched_forever`
  rule out a later recovery from an error.
* **M7.** `graph_trace` relates prefix counts to a traversal of the graph.
  For topologically ordered record references and $n<2^{32}$,
  `export_accepted_iff` equates a positive final word with closure and
  the strict expression budget. `accepted_reference` gives the edge bounds
  on a successful run. `verified_stream_cover` combines these facts with
  coverage and the explicit local validity rule.

The graph supplied to the last equivalence consists of prior wire
references. Name-to-owner requirements form a second relation. The
planner resolves them to a fixed point and replay checks them separately.
An inductive block is atomic. The implementation and the consuming checker
are responsible for identifying the intended records, declarations and
binding structure. The proof does not declare every serialized owner edge
to be backward.

### What must be remembered

The next count concerns the event protocol. It is an additional argument,
outside the Lean file. Fix the selected total $t$. Allow every finite list
of event tuples and observe the packed word after any prefix. Store a live
state as $(x,y)=(s-e,e)$. Its coordinates count ordinary and expression
rows. All such pairs with $x+y\le t$ and $0\le y<2^{30}$ are reachable.
Zero is a separate absorbing outcome.

The first event names the expected pair. A nonempty string of events
therefore succeeds from at most one pair. Its two coordinates can only
increase or stay fixed. Conversely any such increment is realizable by
adding rows, and a skipped row realizes equality. Thus each possible
endpoint $(x,y)$ has $(x+1)(y+1)$ possible starting pairs. Add the
constant failure map and the identity, with only one addition for $t=0$.
This counts the transformations needed to combine independently processed
pieces. It also counts the distinguishable states for reading backwards.
Any two distinct transformations can be distinguished by prepending a
prefix that reaches an input on which they differ.

At $t=3$ there are **11** forward states including failure and **37**
transformations. All 5,632 entries of the finite transition table from the
original compiler C agreed with the Rust implementation and the separate
model. At $t=2^{32}-1$ the forward states require 62 bits under optimal
numbering. The transformations require 122 bits. See
`receipts/state-counts.json` for the formula and observation conditions.
This information cost excludes the graph and applies across possible
event histories. It is neither the memory use on a given archive nor a
throughput estimate.

## Implementations and trust boundary

The Lean compiler emits C via `lean -c`. The 284-line arithmetic
definition in `c99/export_cone_slicer_kernel.c` is verbatim. Its linkage
token is adapted, and four unsigned primitives replace the runtime header.
Both `export_cone_slicer_cert.c` and `ndjson_cone_slicer.c` link that
definition directly. The freestanding object has no undefined symbols,
heap calls or mutable storage. The stream processor is a hosted program.
It allocates tables, performs I/O and computes SHA-256.

The separate `rust/export_cone_slicer.rs` library is hand implemented
against the same transition. It uses `#![no_std]` and
`#![forbid(unsafe_code)]`. The Rust host `rust/check_and_slice.rs` uses
the standard library, forbids unsafe code and needs no external crate.
It works without compiling or loading C. Both implementations expose the
same streaming interface and a binary plan called NDP2.

1. **Plan.** Read the source once, validate dense raw IDs and prior
   references, resolve names and record a compact dependency list. A
   64-bit mask at each vertex represents up to 64 lanes. A descending
   scan propagates bits to prerequisites. If a later binding acquires
   a bit, repeat the scan. Each new bit is supported by a selected path.
   Finite monotone growth terminates at the least closed selection.
2. **Replay.** Read the plan and the same source again. Bitmaps and
   prefix counts provide typed addresses. The implementation maps a typed
   rank to its physical output position and calls the scalar transition
   for each nonsentinel reference of a retained record, for each record
   including skips, and once at the end. Separate checks cover raw IDs,
   sentinel references and owners. `--audit` hashes exactly the output
   `--slice` would write.
3. **Authenticate.** The binary plan contains the ASCII magic `NDP2`,
   64 hex digits of source SHA-256, one active mask, 64 cut endpoints,
   64 lower endpoints and four table sizes. Names and levels include
   the sentinel in the size. Each table contains maximal pairs of run
   length and lane mask, omitting implicit slots. Integers are little
   endian, 64 bits for masks and 32 bits otherwise. A final 64-character
   SHA-256 covers the bytes after the magic up to the trailer. The
   whole-file SHA-256 is different. Pin both the source and request and
   compare the whole plan with an independently produced or trusted plan.

The planner keeps a graph in RAM. Its memory grows with the input.
Replay needs smaller rank tables and position data. Neither operation
needs a 99.7 GB raw file. The supported profile is compact, LF-terminated
UTF-8 [lean4export 3.1.0](https://github.com/leanprover/lean4export/blob/076e8e57707e813375e8f9da8bf989799ace9680/format_ndjson.md)
in the field orders handled by the readers. The limit is 16 MiB per
row including LF, 1,048,576 recorded references per row including its ID,
and at most $2^{32}-2$ lines including the header. Use a 64-bit host.
A general JSON pretty-printer may change the input profile or digest.
Name selectors are dot-separated, in the spelling of this export.

**Treat output as provisional until the entire pipeline succeeds.**
The source hash and unresolved owners can be checked only at EOF. Stage a
slice, require success, compare the ledger and the digest, then give the
file to `con-ron`. A malicious party can replace a plan with another
internally consistent closed selection and recompute its checksum. A
pinned request, independently verified membership and an external digest
anchor address that risk. A checksum alone cannot authenticate intent.

The trusted boundary includes the data-to-graph translation, compilers,
machine, I/O, digest implementation and the checker used for declarations.
The scalar equivalence test also relies on its IR reader and solver.
The Lean slicer proof does not formalize these components or the GLN
mathematics. See the [checker overview](https://github.com/leanprover/con-ron/blob/45af676e734c2abdf6d3178f86bdf945b701b963/OVERVIEW.md#L141-L185)
for the scope of comparison and imported declarations.

## Reproduce the arithmetic checks

These commands assume Bash on a 64-bit Unix system, GNU core utilities
and, for the data steps, `jq`, `awk` and `zstd`. They work from the
package directory or from the root of the public proof repository. Keep
the same shell between blocks. Use a private working directory on a
volume large enough for the **selected** files. The Rust-only route
can skip the Lean, C and solver blocks.

```bash
set -euo pipefail
export LC_ALL=C
umask 077
ROOT=$PWD
PKG=$ROOT
if test -f "$ROOT/certificates/ndjson-slicer/proof/ExportConeSlicerCore.lean"; then
  PKG=$ROOT/certificates/ndjson-slicer
fi
test -f "$PKG/proof/ExportConeSlicerCore.lean"
OUT=$(mktemp -d)
OUT=$(cd "$OUT" && pwd -P)
cd "$PKG"
if test -f SHA256SUMS; then sha256sum -c SHA256SUMS; fi
printf 'Working directory  %s\n' "$OUT"
```

### Lean 4.36.0 and the C source

Use the installed toolchain for the indicated version. The local check
below compiles only the slicing proof.

```bash
L36=$(lean +leanprover/lean4:v4.36.0 --print-prefix)/bin
printf '%s  %s\n' 9b5594423c049a7787a25a46c094da8ad2105934235f8d4de1474b36b955fd37 \
  proof/ExportConeSlicerCore.lean | sha256sum -c -
"$L36/lean" -j1 -D Elab.async=false --root=proof \
  -o "$OUT/ExportConeSlicerCore.olean" -c "$OUT/generated.c" \
  proof/ExportConeSlicerCore.lean
(cd "$OUT" && LEAN_PATH="$OUT" "$L36/leanchecker" --fresh ExportConeSlicerCore)
```

From a full proof repository checkout, the edition check also needs
`leanexport` and `nanoda_bin` as specified in its README. Use the
repository tools for the all-constant axiom audit, the external replay
and the verbatim comparison.

```bash
(cd "$ROOT"
  PATH="$L36:$PATH" ./scripts/recheck.sh --strict-lexical --elegance certificates/ndjson-slicer
  cc -std=c99 -O2 -Wall -Wextra -Werror -pedantic-errors \
    scripts/slice_verbatim.c -o "$OUT/verbatim"
)
"$OUT/verbatim" c99/export_cone_slicer_kernel.c "$OUT/generated.c"
```

The checked file has 65 source theorem declarations. The full public
export for the independent check had 72 theorem roots including generated
ones, and a transitive closure of 603 declarations. The source passed
lexical, elaboration, independent Lean kernel, axiom ledger, external
kernel and proof hygiene checks. The last includes reachability and
unused propositional hypotheses.

### ISO C99

```bash
kernel=c99/export_cone_slicer_kernel.c
cflags=(-std=c99 -O3 -pedantic-errors -Wall -Wextra -Werror)
cc "${cflags[@]}" -ffreestanding -fno-builtin -c "$kernel" -o "$OUT/kernel.o"
nm -u "$OUT/kernel.o" > "$OUT/undefined"
test ! -s "$OUT/undefined"
cc "${cflags[@]}" c99/export_cone_slicer_cert.c "$OUT/kernel.o" -o "$OUT/cert"
cc "${cflags[@]}" c99/ndjson_cone_slicer.c "$OUT/kernel.o" -o "$OUT/c-slice"
cc "${cflags[@]}" c99/verify_memberships.c "$OUT/kernel.o" -o "$OUT/verify-memberships"
"$OUT/cert"
"$OUT/cert" --vectors | sha256sum
```

The integer oracle exercised all $2^{15}$ topologically numbered graphs
on six vertices, all 64 membership sets and all 64 expression labellings.
This gives 134,217,728 traces and 1,442,840,576 transition calls. The
separate vector stream has 155,296 rows with SHA-256
`98b9921040cafe6784121bb5f6fdc59dc9ca5ba10c54364c97060600850f157d`.

### Safe Rust

The tested release is `rustc 1.98.0`. These commands do not call Cargo.

```bash
rustc -Vv
rflags=(--edition=2021 -Dwarnings -C opt-level=3 -C panic=abort)
rustc "${rflags[@]}" --crate-type=lib --crate-name export_cone_slicer \
  rust/export_cone_slicer.rs -o "$OUT/libexport_cone_slicer.rlib"
rustc "${rflags[@]}" rust/check_and_slice.rs \
  --extern export_cone_slicer="$OUT/libexport_cone_slicer.rlib" -o "$OUT/rust-slice"
"$OUT/rust-slice" --self-test --local
rustc --edition=2021 --test rust/word_parity.rs -o "$OUT/word-parity"
"$OUT/word-parity"
```

Cross-check with C when available. The Rust checker requires the pinned
stream, including its order and length. Alternatively transfer an
authenticated copy of that vector stream into a Rust-only environment
and redirect it into `--self-test`.

```bash
"$OUT/cert" --vectors | "$OUT/rust-slice" --self-test
```

The optional `rust/word_parity.rs` is a reusable allocation-free library.
`Check::<N>::push` takes one LF-terminated row containing $N$ unsigned
inputs and an expected output, plus a Rust function of the input array.
`finish` requires the specified row count. The first discrepancy persists.
Supply a separate digest pin for the corpus.

### Checking every scalar input at the IR boundary

A second check covers all $2^{448}$ tuples of seven words in a restricted
bit-vector semantics for the two optimized functions. We used the
x86-64 Linux output of Clang 23.1.1 and rustc 1.98.0. The optional
`verify_scalar_ir.rs` reader requires `memory(none)`, expands the acyclic
control paths, checks the arithmetic side conditions, and fails on
unsupported instructions. It also checks return ranges, complete paths
and the side conditions of signed or unsigned no-wrap operations. An
independent model decodes the two halves and adds the row increment
directly. A different compiler may require a new IR reader.

```bash
"$L36/clang" -isystem "$(gcc -print-file-name=include)" \
  -std=c99 -O3 -ffreestanding -fno-builtin -S -emit-llvm \
  c99/export_cone_slicer_kernel.c -o "$OUT/kernel-c.ll"
rustc "${rflags[@]}" --crate-type=lib --crate-name export_cone_slicer \
  --emit=llvm-ir="$OUT/kernel-rust.ll" rust/export_cone_slicer.rs
rustc "${rflags[@]}" rust/verify_scalar_ir.rs -o "$OUT/verify-ir"
"$OUT/verify-ir" "$OUT/kernel-c.ll" "$OUT/kernel-rust.ll" > "$OUT/check.smt2"
printf 'unsat\nunsat\nunsat\nunsat\nunsat\nsat\n' > "$OUT/expected"
z3 "$OUT/check.smt2" | tee "$OUT/answers"
cmp "$OUT/expected" "$OUT/answers"
```

The five negative results exclude a violation in either function,
a disagreement between them, and a disagreement of either with the
independent model. The sixth query deliberately flips one output bit,
and must have a witness. Z3 versions 5.5.0 and 5.4.1 gave the same
sequence. A separate Boolean encoding of the combined counterexample
query had 33,757 variables and 116,743 clauses. An independent reverse
unit propagation check reached the empty clause after 39,118 derived
clauses. The encoding and the IR semantics remain assumptions of that
cross-check. This result is specific to the scalar functions. The two
parsers, compilers and processors are outside its scope.

## Reproduce the data checks

### Inputs and checker

Use the [challenge archive](https://math.mit.edu/~drew/gln/exports/Results-challenge.ndjson.zst),
[solution archive](https://math.mit.edu/~drew/gln/exports/Results-solution.ndjson.zst)
and [comparator](https://math.mit.edu/~drew/gln/challenge/comparator.json)
from MIT. Retain the original compressed files if available. The file
checks below apply to the original distribution. Repacking Zstandard
frames changes the archive digest. In that case verify the decompressed
digest against `CH` or `SO` as well as the provenance of the repacked
file. The solution in the measured run used 199 concatenated Zstandard
frames with identical decompressed bytes.

Set `DATA` below. To run just the small checks, the challenge file
suffices. Skip the two unrelated file checks in that case. The checker
is the binary from Lean 4.37.1. On the machine used for these tests its
SHA-256 was
`ef7244959fe53aa85dfab5ce08ae0d53c3830f24258871620c8c10957287d5de`.
Binaries for other platforms have different hashes.

```bash
DATA=/absolute/path/to/the/three/files
COMPARATOR=$DATA/comparator.json
CFILE=$DATA/Results-challenge.ndjson.zst
SFILE=$DATA/Results-solution.ndjson.zst
check_pin() {
  printf '%s  %s\n' "$1" "$2" | sha256sum -c -
}
check_pin ed38cb3f4b485b1110c11b77529d609d00f75b31283bc1e75ced2452e8e7b18e "$COMPARATOR"
check_pin 803c1bed10f74e2dff278e6162e6cc042814573a882150335451a0e18b9c2748 "$CFILE"
check_pin 257599ce1ff67123c6f83d8e811325f8a4a8e78fc0b979e37ea6f631adcb9594 "$SFILE"
CR=$(lean +leanprover/lean4:v4.37.1 --print-prefix)/bin/con-ron
test -x "$CR"
sha256sum "$CR"
SLICE=$OUT/rust-slice
# To use the C99 implementation instead, set SLICE=$OUT/c-slice
CH=8877c7ea795aab5af1b892d4075718b2ac6d5c36be3914a2c45814faa4363803
SO=c3072ccce91fe4e6e9cd4019a5508ec39d721cca6058f24f0f20f2fb586dc5c7
```

### A fully checked small example

`--root` makes a one-lane plan. The second pass selects lane 0. The output
contains 281 name rows, 15 universe rows, 839 expressions, 37 declarations
and one header. Five of the declarations are theorems.

```bash
zstd -dc "$CFILE" | "$SLICE" --root Nat.add_comm \
  > "$OUT/nat.ndp" 2> "$OUT/nat-plan.json"
jq -e --arg h "$CH" '.source_sha256==$h and .targets==1' "$OUT/nat-plan.json"
zstd -dc "$CFILE" | "$SLICE" --slice "$OUT/nat.ndp" 0 \
  > "$OUT/nat.pending" 2> "$OUT/nat.json"
jq -e --arg h "$CH" '.source_sha256==$h and .decls==37 and .stubs==0 and .axioms==0' "$OUT/nat.json"
check_pin 0f9763d408202807ad45e7f46de6f2c50acdb8de201b64c3b5bbe8d9269f9a5d "$OUT/nat.pending"
mv "$OUT/nat.pending" "$OUT/nat.ndjson"
"$CR" --verified --jobs=1 "$OUT/nat.ndjson"
```

With both implementations installed, use the same plan to compare every
output byte and the two ledgers. The commands create no second slice.

```bash
for peer in "$OUT/c-slice" "$OUT/rust-slice"
do
  zstd -dc "$CFILE" | "$peer" --slice "$OUT/nat.ndp" 0 \
    2> "$OUT/peer.json" | cmp - "$OUT/nat.ndjson"
  cmp "$OUT/nat.json" "$OUT/peer.json"
done
```

### A positive comparison and a one-field rejection

A useful control is the polymorphic identity function. Here the solution
side is a real one-declaration projection of the challenge export. The
small **artificial** challenge below gives `id` its usual type with a
different local numbering. Replacing the type by a universe produces a
single-field negative control. These are tests of the comparison
interface, independent of the MIT challenge verdict.

```bash
zstd -dc "$CFILE" | "$SLICE" --root id \
  > "$OUT/id.ndp" 2> "$OUT/id-plan.json"
jq -e --arg h "$CH" '.source_sha256==$h and .targets==1' "$OUT/id-plan.json"
zstd -dc "$CFILE" | "$SLICE" --slice "$OUT/id.ndp" 0 \
  > "$OUT/id.pending" 2> "$OUT/id.json"
check_pin 8a03cbb790910ce2ab9e01294959ef9f0280029f6eca85a8caaf78a0dbd4c0cc "$OUT/id.pending"
mv "$OUT/id.pending" "$OUT/id.ndjson"
"$CR" --verified --jobs=1 "$OUT/id.ndjson"
{ head -n 1 "$OUT/id.ndjson"
  cat <<'END'
{"in":1,"str":{"pre":0,"str":"id"}}
{"in":2,"str":{"pre":0,"str":"u"}}
{"in":3,"str":{"pre":0,"str":"α"}}
{"in":4,"str":{"pre":0,"str":"a"}}
{"il":1,"param":2}
{"ie":0,"sort":1}
{"bvar":0,"ie":1}
{"bvar":1,"ie":2}
{"forallE":{"binderInfo":"default","body":2,"name":4,"type":1},"ie":3}
{"forallE":{"binderInfo":"implicit","body":3,"name":3,"type":0},"ie":4}
{"axiom":{"isUnsafe":false,"levelParams":[2],"name":1,"type":4}}
END
} > "$OUT/id-goal.ndjson"
jq -c 'if has("axiom") then .axiom.type = 0 else . end' \
  "$OUT/id-goal.ndjson" > "$OUT/id-bad.ndjson"
"$CR" --verified --jobs=1 --compare "$OUT/id-goal.ndjson" "$OUT/id.ndjson"
rc=0
"$CR" --verified --jobs=1 --compare "$OUT/id-bad.ndjson" "$OUT/id.ndjson" \
  > "$OUT/bad.log" 2>&1 || rc=$?
test "$rc" = 1
grep 'another type' "$OUT/bad.log"
```

The expected sequence is acceptance, acceptance with one justified axiom,
then exit 1 for the altered type. Use distinct files, and always put the
challenge first. In the command-line interface, exit 0 means accepted,
1 rejected, 2 declined and 3 a usage, format or tool error. A signal or
resource failure supplies no verdict.


### Reproduce the seven theorem controls

Start with the exact first 100,000 rows of the challenge. Append the
name `BoundaryProbe` and five expressions for `True`, `True.intro`,
`False`, `Nat` and `0`. Each test adds a single declaration. This
exercises the original export parser and the theorem branch of the
checker. It also distinguishes a rejected witness from a declined
additional assumption. The script consumes the full compressed stream
to check for a decompression error. Only the short prefix is kept in
the shell. It requires the absolute `OUT` and `CR` set above.

```bash
set -euo pipefail
probe=$(mktemp -d "$OUT/probe.XXXXXXXX")
prefix=$(zstd -dc "$CFILE" | sed -n '1,100000p')
test "$(printf '%s\n' "$prefix" | sha256sum | cut -d' ' -f1)" = \
  205a1b47f24c5dedbcf2b15d146596664a137c153d6e1f8d1a831761808df79f

write_probe() {
  printf '%s\n' "$prefix"
  cat <<'END'
{"in":10026,"str":{"pre":0,"str":"BoundaryProbe"}}
{"const":{"name":580,"us":[]},"ie":88203}
{"const":{"name":581,"us":[]},"ie":88204}
{"const":{"name":473,"us":[]},"ie":88205}
{"const":{"name":52,"us":[]},"ie":88206}
{"ie":88207,"natVal":"0"}
END
  case $1 in
    proof)     type=88203 value=88204 ;;
    invalid)   type=88205 value=88204 ;;
    numeral)   type=88206 value=88207 ;;
    claim)     type=88203 value= ;;
    different) type=88205 value= ;;
    *) return 3 ;;
  esac
  if test -n "$value"; then
    printf '{"thm":{"all":[10026],"levelParams":[],"name":10026,"type":%u,"value":%u}}\n' "$type" "$value"
  else
    printf '{"axiom":{"isUnsafe":false,"levelParams":[],"name":10026,"type":%u}}\n' "$type"
  fi
}
try_probe() (
  set -euo pipefail
  cd "$probe"
  rc=0
  write_probe "$3" > "$3.ndjson"
  args=("$3.ndjson")
  if test "$#" -eq 4; then
    write_probe "$4" > "$4.ndjson"
    args=(--compare "$3.ndjson" "$4.ndjson")
  fi
  sha256sum -- "$3.ndjson" ${4:+"$4.ndjson"} > "$2.sha256"
  "$CR" --verified --jobs=1 "${args[@]}" > "$2.out" 2> "$2.err" || rc=$?
  sha256sum -c --quiet "$2.sha256"
  unlink "$3.ndjson"
  if test "$#" -eq 4; then unlink "$4.ndjson"; fi
  printf '%s\t%s\n' "$2" "$rc"
  test "$rc" = "$1"
)
try_probe 0 valid proof
try_probe 1 nonprop numeral
try_probe 1 badproof invalid
try_probe 2 extra claim
try_probe 0 linked claim proof
try_probe 1 wrong different proof
try_probe 1 invalid_provider claim invalid
unset prefix
grep -Fq 'type of theorem is not a proposition' "$probe/nonprop.err"
grep -Fq 'type mismatch in theorem' "$probe/badproof.err"
grep -Fq 'non-standard axiom' "$probe/extra.err"
grep -Fq 'BoundaryProbe justified by the solution' "$probe/linked.out"
grep -Fq 'has another type' "$probe/wrong.err"
grep -Fq 'type mismatch in theorem' "$probe/invalid_provider.err"
```

Read the two columns as the test name and the actual exit code. The
expected codes in order are `0 1 1 2 0 1 1`. Each input digest is
rechecked before that temporary file is unlinked. The diagnostic files
remain under `$probe`. These tests are small enough to run without the
solution archive.
## The 31-lane cover

A lane is a set of roots closed under the recorded dependencies. The bit identifies a selection. Several lanes can share a worker or exceed
its available memory. Up to 64 lanes share the two passes. The two main request
files assign 31 of them to the cover.

* Lanes **0–28** correspond to the 29 headline theorems. Each also
  includes every comparator target in the corresponding raw challenge
  cone. Use the same names as seeds on both sides. A one-root closure
  on the solution side can differ from this paired selection.
* Lane **29** adds the **19 targets** absent from those challenge
  cones. Their one-based positions in `comparator.json` are
  `57, 344, 915, 1633, 1676, 1678, 1726, 1736, 2023, 2025, 2026,
  2027, 2147, 2148, 2209, 2225, 2271, 2413, 3850`. The paired request
  also includes the 314 other comparator targets encountered in their
  dependencies. The file `extra19.ids` isolates the 19 original seeds.
* Lane **30** takes the closure of every record missed by the first
  30 lanes. Its seeds are computed independently for each input.
  This step includes unnamed support records as well as declarations.

| Challenge selection | Declaration records | Comparator targets | Direct proof holes |
| --- | ---: | ---: | ---: |
| 29 headline cones, union | 114,327 | 3,839 | 499 |
| Additional lane, including overlap | 48,628 | 333 | 133 |
| Residual closure, including overlap | 412 | 0 | 0 |
| **Union of all 31** | **114,378** | **3,858** | **516** |

We located each comparator name at a theorem declaration and followed
expression children to identify direct occurrences of `sorryAx`. Of
the extra 19, **17** contain such an occurrence. A referenced theorem
can itself contain a hole, which explains why these columns answer
different questions. Four additional declarations remain after all
named challenge cones have been combined. On the solution side the
29 single-root cones already cover 2,314,916 declaration records,
leaving three. The two residuals must be computed separately.

### Plans and a byte-exact round trip

Expand the indices in `requests/`. The requests use single spaces and LF.
The plan builder treats `#` at the start of a line as a comment. A literal
`#N` inside an index file needs expansion first.

```bash
(
cd "$PKG/requests"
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
)
```

| Solution selection | Declaration records | Comparator targets | Expressions |
| --- | ---: | ---: | ---: |
| 29 headline cones, union | 2,314,916 | 3,858 | 1,691,763,034 |
| Additional lane, including overlap | 78,828 | 354 | 12,741,146 |
| Residual closure, including overlap | 406 | 0 | 13,373 |
| **Union of all 31** | **2,314,919** | **3,858** | **1,691,763,039** |

For each side we compared lanes 35–63 against an independent selector at
every original name, level, expression and declaration ID. Intersecting
the two sets of runs checked **50,299,332,982** membership decisions,
including **29,984,241,027** positive decisions. Every bit agreed.
Lanes 0–28 also matched lanes 35–63 at every original ID on both pinned
files. The solution proof graph can reach more comparator names than the
challenge graph. The equality here is between the two ways of choosing
roots *within each file*.

The files `receipts/challenge-locator.tsv` and
`receipts/solution-locator.tsv` give a witness for each comparator entry.
The first four columns are the one-based comparator position,
declaration ordinal, source line and name ID. The fifth is a 16-digit
hexadecimal mask, with bit zero on the right. The challenge has a sixth
column for direct holes. For example, looking up position 57 reveals
one of the 19 extra targets.

```bash
sed -n '57p' "$OUT/names"
awk -F '\t' '$1==57' "$PKG/receipts/challenge-locator.tsv"
```

Compute the plans one at a time. The large run needs substantial RAM
for a dependency graph and the lane masks. The 64-bit masks alone for
the solution occupy about 12.8 GiB. Keep an additional allowance for
the dependency list, name bindings, scratch space and other processes.
Use `--summary` before materializing any proposed output.

```bash
make_selection() {
  local side=$1 archive=$2 expected=$3
  zstd -dc "$archive" | "$SLICE" --plan "$OUT/$side.txt" \
    > "$OUT/$side.pending" 2> "$OUT/$side-plan.json"
  jq -e --arg pin "$expected" '.source_sha256==$pin and .targets==3858' \
    "$OUT/$side-plan.json"
  mv "$OUT/$side.pending" "$OUT/$side.ndp"
  sha256sum "$OUT/$side.ndp"
}
make_selection challenge "$CFILE" "$CH"
check_pin 9abd8dbd25791fd4a5f4763f4d6a07c4e905f8f1b12e8768be68af41ba636b24 "$OUT/challenge.ndp"
make_selection solution "$SFILE" "$SO"
check_pin 69ca396bacbd667132c896e0bf931b9000f7a41f80411c313fe409972f12ca88 "$OUT/solution.ndp"
```

`--summary` reads only a plan. The equality between selected and source
counts below uses a union of bitmaps in a common domain. Summing the
counts of individual lanes would give a misleading result.

```bash
lanes=$(seq -s, 0 30)
for side in challenge solution
do
  "$SLICE" --summary "$OUT/$side.ndp" "$lanes" > "$OUT/$side-cover.json"
  jq -e '.rows==.source_rows and .decls==.source_decls and .cut==0' "$OUT/$side-cover.json"
  jq '{names,levels,exprs,decls,within_budget}' "$OUT/$side-cover.json"
done
zstd -dc "$CFILE" | "$SLICE" --audit "$OUT/challenge.ndp" "$lanes" > "$OUT/roundtrip.json"
jq -e --arg h "$CH" \
  '.sha256==$h and .source_sha256==$h and .bytes==1081293505 and .stubs==0' "$OUT/roundtrip.json"
```

Here `--audit` streams the entire challenge through the output calculation.
The default rendering preserves field order. With the full union it
reproduced the 1,081,293,505 source bytes exactly, also checked with
`cmp`. The C and Rust plans and ledgers matched. The solution union
exceeds the row budget, so a replay of that union as one slice is
deliberately refused. The summary remains available.

### Checking every lane in one source pass

The optional C99 program `verify_memberships` takes the plan, expanded
request and **body** digest. It builds an index over the membership runs.
It uses the same decoder and scalar for raw records as the C99 slicer
and checks the result of planning with a different algorithm. For each
wire edge it tests inclusion of the entire required lane mask in the
endpoint mask. The only omitted bits are explicit cuts of the theorem
value field. Uses of a constant contribute their lane bits to a union
indexed by its original name. At EOF this union must be contained in
the mask of the unique declaration binding that name. This final test
also handles later bindings and mutual blocks.

A successful exit certifies the requested inclusions and uncut cover
under this decoder. The program does not prove minimality, construct
an over-budget slice or type-check declarations. The `--theorems` option
requires the named targets to be theorems. With this option the program
writes their locations to stdout and the ledger to stderr.

```bash
check_memberships() {
  local side=$1 archive=$2 body=$3
  local index="$PKG/receipts/$side-locator.tsv"
  zstd -dc "$archive" | "$OUT/verify-memberships" \
    "$OUT/$side.ndp" "$OUT/$side.txt" "$body" --theorems \
    > "$OUT/$side-targets.tsv" 2> "$OUT/$side-memberships.json"
  jq -e --arg b "$body" '.plan_body_sha256==$b and
    .cover=="000000007fffffff" and .covered and .closure and
    .target_rows==3858 and .target_names==3858' "$OUT/$side-memberships.json"
  tail -n +2 "$index" | cut -f2-5 | LC_ALL=C sort -k1,1n \
    | cmp - "$OUT/$side-targets.tsv"
}
check_memberships challenge "$CFILE" fa60320e2afff2239928ab31838c38b4bef22808679a7556994551bfee41b9ed
check_memberships solution "$SFILE" 4caaa462a214e2c10034a4f99eabe47a1066689de6e9a8e6cd4e4ad51b6495a8
```

The challenge audit checked 42,096,972 typed references, including
56,833 implicit entries and 471,236 uses of declaration owners. The
first 30 lanes left 14 records as residual seeds. Closing those seeds
accounts for the larger residual row in the table.

The solution audit consumed **99,741,333,546 bytes** in one pass over
the decoded input. It checked **3,547,353,573** wire references, including
640,925 implicit entries and 5,669,750 references to declaration owners.
The 11 residual seeds yielded three new declaration records. The result
named every requested theorem. The 3,858 witnesses agreed byte for byte
with a second census sorted by original declaration ordinal. The run
took 32 min 6 s with peak resident memory of 601,856 KiB on a shared
machine. This excludes planning and checking proofs. The larger count
of 133,656,784,438 is the number of required explicit references across
**all active lane bits**, including overlapping selections and cut tests.

### From constant names to declaration groups

A smaller independent check concerns the places where constants become
available. An expression can refer to a name before the declaration
group that introduces it has been read. The rule tested here is that
every such use has an owner **by the next declaration, inclusive**.
First register all names in the group. Then resolve the constant and
projection uses since the preceding group, followed by the references
in the declaration descriptors. This order accommodates a mutual block.
Every name must have exactly one owner. A repeated expression used
later still refers to the same owner.

On the two exports this gives the following counts. A binding is one
name introduced by a group. A reference is counted at its occurrence
in the input, without expanding repeated expressions.

| Input | Groups | Bindings | Referenced bindings | References to earlier groups | References within the current group |
| --- | ---: | ---: | ---: | ---: | ---: |
| Challenge | 114,378 | 119,657 | 117,683 | 340,751 | 130,485 |
| Solution | 2,314,919 | 2,375,809 | 2,349,788 | 3,170,088 | 2,499,662 |

There is a useful small example in both inputs. In group 273, at
line 10,121, the rules of `Lean.Syntax.rec_2` refer to `List.nil`
and `List.cons` from group 16. The rules of `Lean.Syntax.rec_1`
refer to `Array.mk` from group 17. Looking only at `const` and
`proj` expressions would miss those three references. They are the only references to earlier
groups among the declaration descriptors in each file.

<details>
<summary>Reconstruct the owner counts in a single pass with jq and mawk</summary>

This recipe relies on the spelling, record order and field layout of
the pinned exports. It inspects only the owner events. It does not
replace the checks of table references, lane inclusion or typing.
`C` records identify constants and `P` records identify projections.
On a `D` record, the count gives the number of introduced names
following it. The remaining fields are uses in the descriptor. The
sign of the saved group number records whether a name has been used.

```bash
set -euo pipefail
export LC_ALL=C
owner_rows() {
  grep -aF -e '{"const":' -e ',"proj":{' -e '{"axiom":' -e '{"def":' \
        -e '{"thm":' -e '{"opaque":' -e '{"quot":' -e '{"inductive":' |
  jq -r '
    def members:
      if has("inductive") then
        .inductive | .types[],.ctors[],.recs[]
      else
        (.thm // .def // .axiom // .opaque // .quot // error("declaration"))
      end;
    def owner:
      .all[]?, .ctors[]?, (.induct // empty), (.ctor // empty), .rules[]?.ctor;
    if has("const") then ["C",.const.name]
    elif has("proj") then ["P",.proj.typeName]
    else
      [members] as $m |
      ["D",($m|length), ($m[].name), ($m[] | owner)]
    end | @tsv
  '
}
owner_order() {
  mawk -v priorSide="$6" -v maxName="$1" -v decls="$2" -v bindings="$3" -v refs="$4" -v used="$5" '
    function reject() {bad=1; exit 1}
    function checked(s) {
      if(s !~ /^[1-9][0-9]*$/ || s+0>maxName) reject()
      return "n" s
    }
    function use(k,x,   d) {
      if(!(k in home)) reject()
      d=home[k]
      if(d>0){ seen++; home[k]=-d }
      else d=-d
      if(d>n) reject()
      if(d==n){same++; if(x) sameExpr++}
      else {prior++; if(x) priorExpr++; else if(length(priorSide)>0)print n,k,d >priorSide}
    }
    $1=="C" || $1=="P" {
      if(NF!=2) reject()
      pending[++count]=checked($2)
      if($1=="C") constants++
      else projections++
      next
    }
    $1=="D" {
      if($2 !~ /^[1-9][0-9]*$/ || $2+2>NF) reject()
      n++
      if($2>largest) largest=$2
      for(i=3;i<=$2+2;i++){
        k=checked($i)
        if(k in home) reject()
        home[k]=n
        size++
      }
      for(i=1;i<=count;i++)use(pending[i],1)
      count=0
      for(i=$2+3;i<=NF;i++)use(checked($i),0)
      next
    }
    { reject() }
    END {
      if(bad || count || n!=decls || size!=bindings ||
         same+prior!=refs || seen!=used || sameExpr+priorExpr!=constants+projections)
        exit 1
      print n,size,seen,prior+0,same+0,constants+0,projections+0,priorExpr+0,sameExpr+0,largest
    }
  '
}
area=$(mktemp -d "$OUT/owners.XXXXXXXX")
audit_owners() {
  local key=$1 archive=$2 expected=$3
  shift 3
  local base=$area/$key
  mkfifo "$base.pipe"
  sha256sum < "$base.pipe" > "$base.sha256" &
  local digest_job=$!
  zstd -dc "$archive" | owner_rows | tee "$base.pipe" |
    owner_order "$@" "$base.cross" > "$base.tally"
  wait "$digest_job"
  test "$(cat "$base.sha256")" = "$expected  -"
  cat "$base.tally"
  head -n 3 "$base.cross"
}
audit_owners challenge "$CFILE" \
  66466f5676ab802450ecd3201e9b307ac2fbbb520fa48811c20ca2cb6dfd9a52 \
  711324 114378 119657 471236 117683
audit_owners solution "$SFILE" \
  458184bc599df5582917a5fa9eb6cd649aaeea8762e4b6a4d99a402a5767fc77 \
  20514150 2314919 2375809 5669750 2349788
```

The five numeric arguments are the largest name ID, group count,
binding count, owner-reference count and number of referenced
bindings. Each tally starts with the five numbers in the table.
The remaining five give constant occurrences, projection occurrences,
their combined references to earlier and current groups, and the
largest number of bindings introduced by one group. The first three
descriptor references to earlier groups should read `273 n87 16`,
`273 n88 16` and `273 n96 17`. The event digest covers the tab-separated
records produced by `jq -r`, including the final LF.

</details>

### Count distinct application and lambda nodes

This is a separate calculation from checking the wire references. A
count of serialized applications could overstate the number of arena
slots. Two rows can describe the same expression. Here is a sufficient
test for ruling out that possibility on **these** solution bytes.

Use the fields read by the
[parser for names, levels and expressions](https://github.com/leanprover/con-ron/blob/45af676e734c2abdf6d3178f86bdf945b701b963/crates/con-ron-core/src/frontend/export_c.rs#L436-L659).
For each table row make a key from the constructor, scalar fields and
ordered **original child IDs**. Use decoded text, ordered universe
lists and natural literals without leading zeros. Discard binder display
names, binder flags and the `letE` dependency flag. The projection index
and the de Bruijn index are significant. The two implicit zeros are
the only anonymous name and zero level in this export. The table
checker first verifies the relevant field shapes and the backward
order of child references.

**Why local keys suffice.** Suppose some two distinct IDs first denote
the same parsed node. Choose the pair whose later definition comes
earliest in the stream. Equality forces the same constructor, equal
scalar fields and pairwise equal children in that constructor's field
order. All those children occur earlier. Minimality forces equal child
IDs, so the two keys coincide. Thus the absence of duplicate keys,
**across all three tables**, implies injectivity. A duplicate makes
this test inconclusive. The argument concerns syntactic nodes after
parsing. It makes no claim that their denotations are unequal.

An ordinary closed projection preserves this conclusion for the
retained nodes. It keeps all children and renumbers their IDs by
a bijection. Every distinction between retained trees survives. For an application, a slot is determined by the
[function and argument](https://github.com/leanprover/con-ron/blob/45af676e734c2abdf6d3178f86bdf945b701b963/crates/con-ron-core/src/arena/store.rs#L3897-L3916).
For a lambda it is determined by the
[domain and body](https://github.com/leanprover/con-ron/blob/45af676e734c2abdf6d3178f86bdf945b701b963/crates/con-ron-core/src/arena/store.rs#L3956-L3975).
A fixed permutation of fields in a key leaves equality unchanged.

**Result.** The 1,712,300,747 table rows gave as many distinct keys.
In particular, all **1,133,350,424** applications in the common
intersection are distinct, **59,608,600** more than the wide table
permits. The earlier label count of 1,133,350,423 is an independent,
slightly weaker bound. The two counts of distinct lambdas agree
exactly with that earlier calculation.

For the full measurement we sorted 1,685,384,057 binary constructor
keys. A two-bit tag and two ordered 31-bit child IDs fit exactly into
one 64-bit word on this file. Assigning each word to a range by its
larger child ensures that two equal words are sorted together. The
other 26,916,690 keys were tested separately. Their sorted labels had no
collisions, and GNU sort independently counted the same number of
distinct text keys. The
[observations](OBSERVATIONS.json) give the counts by constructor under
`constructor_keys`. The argument distinguishes syntax only.

<details>
<summary>Independent reconstruction with standard command-line tools</summary>

Use the already verified `SFILE` and `solution.ndp`. The following
reference calculation uses GNU `od`, `grep` and `sort`, `mawk`, `jq`
1.8.2 and `zstd`. It assumes the column order and layout of the
**pinned** NDJSON. It is not a general JSON parser. The first sort
handles the smaller families. The second sort handles the three large
binary constructors. Set `OUT` on a volume with room for compressed
sort runs. This calculation can require tens of gigabytes of scratch
space. It never writes a copy of the complete raw export.

In this plan the four-table counts end at byte offset 604. The name
and level tables occupy 293,087 and 4,516 runs of 12 bytes, so the
expression runs start at byte 3,571,840. There are 18,124,530 runs.
Read each as a 32-bit count and two mask words, all little endian.
The upper word's bits 9 through 31 select the single-root lanes 41
through 63, corresponding to ranks 7 through 29. The script also
checks agreement with bits 6 through 28 of the lower word in every
run. A code of 3 marks an expression common to all 23. Code 1 marks
the rest of rank 7. Code 0 marks everything else. The expression
index is zero based.

```bash
set -euo pipefail
export LC_ALL=C
keys=$(mktemp -d "$OUT/keys.XXXXXXXX")
PLAN=$OUT/solution.ndp
check_pin 69ca396bacbd667132c896e0bf931b9000f7a41f80411c313fe409972f12ca88 "$PLAN"
count_unique() {
  LC_ALL=C sort --parallel=1 -S 256M -T "$keys" \
    --compress-program=zstd -u | wc -l
}
cat > "$keys/nonbinary.jq" <<'JQ'
if has("in") then
    if has("num") then [0,.num.pre,.num.i] else [1,.str.pre,.str.str] end
  elif has("il") then
    if has("param") then [2,.param] elif has("succ") then [3,.succ]
    elif has("max") then [4,.max] elif has("imax") then [5,.imax]
    else error("unknown level") end
  elif has("ie") then
    if has("bvar") then [6,.bvar]
    elif has("sort") then [7,.sort]
    elif has("const") then [8,.const.name,.const.us]
    elif has("letE") then [9,.letE.type,.letE.value,.letE.body]
    elif has("proj") then [10,.proj.typeName,.proj.idx,.proj.struct]
    elif has("natVal") then [11,(.natVal|sub("^0+";""))]
    elif has("strVal") then [12,.strVal]
    else error("unexpected expression") end
  else empty end
JQ
cat > "$keys/pairs.awk" <<'AWK'
/^\{"app":/ {
      if (NF!=9 || $2!="{\"arg\"" || $4!="\"fn\"" || $7!="\"ie\"") exit 1
      print "A",$3,$5,$8
      next
    }
    /^\{"ie":[0-9]+,"lam":/ {
      if (NF!=13 || $6!="\"body\"" || $10!="\"type\"") exit 1
      print "L",$7,$11,$2
      next
    }
    /^\{"forallE":/ {
      if (NF!=13 || $4!="\"body\"" || $8!="\"type\"" || $11!="\"ie\"") exit 1
      print "F",$5,$9,$12
    }
AWK
cat > "$keys/count.awk" <<'AWK'
function advance(   line,v) {
    if ((getline line < mask) != 1 || split(line,v," ")!=2 ||
        v[1]<=0 || v[2]!~/^(0|1|3)$/) { bad=1; exit 1 }
    limit+=v[1]
    code=v[2]+0
  }
  NF!=4 || $2+0>=$4+0 || $3+0>=$4+0 || $4+0<=last {bad=1; exit 1}
  {
    last=$4+0
    while (last>=limit) advance()
    if ($1=="A") { a++; if (code==3) common++ }
    if ($1=="L") { l++; if (code%2) seven++ }
    if ($1=="F") f++
    print $1,$2,$3
  }
  END {
    if (bad) exit 1
    printf "%.0f %.0f %.0f %.0f %.0f\n",a,l,f,common,seven > report
  }
AWK
od --endian=little -An -v -tu4 -w12 -j3571840 -N217494360 "$PLAN" |
  mawk 'function emit() { if (n) print n,old }
  BEGIN { OFMT="%.0f"; old=0 }
  {
    if (NF!=3 || $1<=0) exit 1
    bits=int($3/512)
    if (bits!=int($2/64) % 8388608) exit 1
    code=(bits==8388607 ? 3 : bits%2)
    if (code!=old) { emit(); old=code; n=0 }
    n+=$1
    total+=$1
  }
  END {
    emit()
    if (NR!=18124530 || total!=1691763039) exit 1
  }' > "$keys/segments"
mawk '
  { all+=$1; if ($2==3) common+=$1; if ($2%2) seven+=$1 }
  END {
    print NR,all,common,seven
    exit !(NR==123357 && all==1691763039 &&
           common==1229391490 && seven==1617991704)
  }' "$keys/segments"
nonbinary_keys() {
  grep -aEv '^(\{"app":|\{"forallE":|\{"ie":[0-9]+,"lam":)' | jq -c -f "$keys/nonbinary.jq"
}
pair_keys() {
  mawk -F'[:,}]' -f "$keys/pairs.awk" |
    mawk -v mask="$keys/segments" -v report="$keys/counts" -f "$keys/count.awk"
}
```

An optional short test uses the first million source rows. It expects
96,697 and 891,945 distinct keys. The first group comprises names,
levels and expressions other than applications, lambdas and universal
quantifiers. The other group comprises those three constructors.
The early close can return 141 from the decompressor. This is the only
step below that permits it.

```bash
first_million() (
  set +e
  zstd -dc "$SFILE" | head -n 1000000
  rc=("${PIPESTATUS[@]}")
  set -e
  case "${rc[*]}" in "141 0"|"0 0") ;; *) exit 1 ;; esac
)
count=$(first_million | nonbinary_keys | count_unique)
test "$count" -eq 96697
count=$(first_million | pair_keys | count_unique)
test "$count" -eq 891945
cat "$keys/counts"
```

The five printed counts should be `725083 92502 74360 725083 92502`.
To run the complete calculation, use the following two streaming reads.

```bash
count=$(zstd -dc "$SFILE" | nonbinary_keys | count_unique)
test "$count" -eq 26916690
count=$(zstd -dc "$SFILE" | pair_keys | count_unique)
test "$count" -eq 1685384057
test "$(cat "$keys/counts")" = '1558188331 80141359 47054367 1133350424 76424918'
cat "$keys/counts"
```

The five final counts are all applications, lambdas and universal
quantifiers, followed by the applications in the common intersection
and the lambdas in rank 7. The two distinct-key counts sum to
1,712,300,747, exactly the number of source lines minus the header
and 2,314,919 declaration rows. Both streams must reach end of file.
A partial sort, an unknown row format or a failed count invalidates the
calculation.

</details>


### Check a real paired cone

Use the paired lane number in the table below. The example uses
`Results.periodRings`. Each replay is a fresh streaming read.
`--canonical` orders inductive components and metadata in the comparison
layout. It retains dense one-based positive level IDs. Some other
published layouts reserve an extra slot for a zero appearing in an array
of levels. Compare bytes only for the same numbering convention.

```bash
emit_part() {
  local side=$1 archive=$2 mask=$3 pin=$4 tag=$5
  "$SLICE" --summary "$OUT/$side.ndp" "$mask" > "$OUT/$tag-size.json"
  jq -e '.within_budget and .decls>0 and .cut==0' "$OUT/$tag-size.json"
  zstd -dc "$archive" | "$SLICE" --slice "$OUT/$side.ndp" "$mask" --canonical \
    > "$OUT/$tag.pending" 2> "$OUT/$tag.json"
  jq -e --arg h "$pin" --slurpfile size "$OUT/$tag-size.json" \
    '.source_sha256==$h and .plan_body_sha256==$size[0].plan_body_sha256 and
     .stubs==0 and .exprs==$size[0].exprs and .decls==$size[0].decls' "$OUT/$tag.json"
  check_pin "$(jq -er .sha256 "$OUT/$tag.json")" "$OUT/$tag.pending"
  mv "$OUT/$tag.pending" "$OUT/$tag.ndjson"
}
emit_part challenge "$CFILE" 5 "$CH" period-challenge
emit_part solution "$SFILE" 5 "$SO" period-solution
check_pin 4cec0251053cbdcebb2155462375a130318159d4df12fa61e02cc5d14f93f989 "$OUT/period-challenge.ndjson"
check_pin bb6324bab75d62cf208cc815166661ac87d89c3d20ad257f4576382091cd8620 "$OUT/period-solution.ndjson"
"$CR" --verified --jobs=1 "$OUT/period-solution.ndjson"
"$CR" --verified --jobs=1 --compare "$OUT/period-challenge.ndjson" "$OUT/period-solution.ndjson"
```

For `Results.periodRings` we fed the full decoded input to both portable
hosts at once. A third process compared every output byte and computed
a separate digest. This required no uncompressed source copy. Both
comparisons passed. See `receipts/paired-period.json`. These are dense
output tests. Checker results use the exact files identified in the
[run records](#record-of-the-independent-checks).

| Stream | Lines | Declarations | Expressions | Bytes |
| --- | ---: | ---: | ---: | ---: |
| Challenge | 4,991,317 | 42,416 | 4,686,318 | 267,919,173 |
| Solution | 13,466,098 | 67,206 | 12,956,049 | 716,978,877 |

The local `check_pin` in `emit_part` verifies the write
against this run's digest. It does not authenticate the producer.
The solution is checked first in isolation. Comparison checks the solution
and requires the challenge holes to be justified under the checker's
comparison rules. This does not require byte identity of proofs sharing
a statement. Report the two exit codes separately.

### Reproduce the alternate level numbering for this pair

The two dense files above also determine the bytes of a second
comparison layout. It leaves positive level slot 1 unused. Increase
each positive level ID and each reference to it by one. Keep the
implicit zero and all name and expression IDs unchanged. This is a
bijection onto the *occupied* level slots in that layout. The dense
ordinal theorem applies to the inputs of this conversion.

The following block uses `jq` 1.8.2. An isolated shell makes the
directory change and the no-overwrite option local. Start with a
fresh directory for this step, or keep the previous outputs under
different names. No copy of the complete raw export is needed.

```bash
(
set -euo pipefail
set -C
cd "$OUT"
sha256sum -c - <<'DENSE'
4cec0251053cbdcebb2155462375a130318159d4df12fa61e02cc5d14f93f989  period-challenge.ndjson
bb6324bab75d62cf208cc815166661ac87d89c3d20ad257f4576382091cd8620  period-solution.ndjson
DENSE
for side in challenge solution; do
  jq -Mc '
    def bump: if . == 0 then 0 else . + 1 end;
    if .il then .il += 1 |
      if .succ then .succ |= bump
      elif .max then .max |= map(bump)
      elif .imax then .imax |= map(bump)
      else . end
    elif .sort then .sort |= bump
    elif .const then .const.us |= map(bump)
    else . end
  ' "period-$side.ndjson" > "receipt-$side.ndjson"
done
sha256sum -c - <<'RECEIPT'
b732a5d0f152247af68a09046ee61f0ebf2001e5ec3384f3ba94bfb7accda12e  receipt-challenge.ndjson
9011c4872147e782eb41a609c8b79bea953627f26ef56344748a8e5922df07ea  receipt-solution.ndjson
RECEIPT
for kernel in "$CR" "$(dirname "$CR")/con-leche"; do
  "$kernel" --verified --jobs=2 --progress=120s receipt-solution.ndjson
  "$kernel" --verified --jobs=2 --progress=120s --compare receipt-challenge.ndjson receipt-solution.ndjson
done
)
```

Across the two files, the conversion was checked against 18,457,415
rows and 984,900,229 output bytes by hashing and by direct comparison
to end of file. Both file digests above refer to this pair only.
Changes to floating-point rendering, whitespace or key order in
another serializer can change the bytes. A file hash by itself gives
no checker verdict.

### A controlled theorem cut

Lanes 31–33 belong only to the solution plan. Lane 31 is the closure of
declarations through row 850,000,000. Lane 32 starts with the remaining
declarations. Lane 33 uses the same suffix roots but replaces a requested
theorem in the interval $(1{,}000{,}000,850{,}000{,}000]$ by an axiom
with its remapped signature. In the example the output is audited without
being written to disk.

```bash
"$SLICE" --summary "$OUT/solution.ndp" 33 > "$OUT/cut-size.json"
if jq -e '.within_budget and .keep==1000000 and .cut==850000000' "$OUT/cut-size.json"
then
  zstd -dc "$SFILE" | "$SLICE" --audit "$OUT/solution.ndp" 33 --allow-cuts \
    > "$OUT/cut.json"
  jq '{sha256,lines,decls,theorems,axioms,stubs,keep,cut}' "$OUT/cut.json"
fi
```

To examine the records, substitute `--slice` for `--audit`, redirect
standard output to a temporary file and standard error to the ledger.
A cut requires explicit consent. Its count is reported separately from
original axioms. The rule affects theorem bodies only. The original type
is retained, and any expression needed elsewhere survives.

A cut file introduces obligations. Keep a manifest pairing every stub
with the theorem producer, original signature and retained definitions.
Prove the order of the producers and supply the checker's evidence for
the consumers. The flag `--allow-cuts` does not relax the rules of
`con-ron`. In particular, adding arbitrary axioms to the solution in an
ordinary NDJSON comparison does not discharge those obligations.

### Compare the two typed suffix streams without storing either file

The projection below is the physical suffix with a dependency-closed
import section and 111,715 explicit theorem obligations. The import
section retains the bodies of 7,469 theorems and all required
definitions, opaque witnesses and inductive families. There are
805,354 retained proof terms across the two sections of this file,
plus three original axiom declarations and 111,715 typed assumptions.
A single standalone check of this projection cannot discharge those
assumptions.

We supplied both portable implementations with the same full decoded
source and the same plan. The two outputs agreed to end of file at
**51,048,708,525 bytes**, on all 897,852,599 lines. A separate digest of
the compared stream agreed with the two byte-identical ledgers.
The common SHA-256 is `adc4dcfc99a2c7bdfa39f0faa229593f8745b59930757ed7ca908505dd6af8c0`. This checks transport and projection.
It gives no independent acceptance of any theorem.

<details>
<summary>Streaming check with both portable builds</summary>

This version uses two independent decompression streams. Each blocking
input reader can advance without waiting for the other reader to fill
an output buffer. The FIFOs have private names. Check the return
codes of both pipelines and the byte comparator. The ledgers stay
in a new directory under `OUT`.

```bash
check_stream_pair() (
  set -euo pipefail
  archive=$1; plan=$2; lanes=$3; src=$4; expected=$5; shift 5
  test -x "$OUT/c-slice" && test -x "$OUT/rust-slice" || exit 1
  test -r "$archive" && test -r "$plan" || exit 1
  pair=$(mktemp -d "$OUT/pair.XXXXXXXX") || exit 1
  mkfifo "$pair/c-data" "$pair/rust-data" || exit 1
  (
    zstd -dc "$archive" |
      "$OUT/c-slice" --slice "$plan" "$lanes" "$@" 2>"$pair/c.json" |
      tee "$pair/c-data" | sha256sum > "$pair/hash"
  ) &
  pid_c=$!
  (
    zstd -dc "$archive" |
      "$OUT/rust-slice" --slice "$plan" "$lanes" "$@" 2>"$pair/rust.json"
  ) > "$pair/rust-data" &
  pid_r=$!
  ok=1
  cmp "$pair/c-data" "$pair/rust-data" || ok=0
  wait "$pid_c" || ok=0
  wait "$pid_r" || ok=0
  unlink "$pair/c-data"
  unlink "$pair/rust-data"
  test "$ok" = 1 || exit 1
  cmp "$pair/c.json" "$pair/rust.json" || exit 1
  test "$(cut -d' ' -f1 "$pair/hash")" = "$expected" || exit 1
  jq -e --arg h "$expected" --arg s "$src" \
    '.sha256==$h and .source_sha256==$s and .bytes>0' "$pair/c.json" || exit 1
  cat "$pair/c.json"
)
check_stream_pair "$SFILE" "$OUT/solution.ndp" 33 "$SO" \
  adc4dcfc99a2c7bdfa39f0faa229593f8745b59930757ed7ca908505dd6af8c0 \
  --allow-cuts
```

</details>

### Distinguish the physical prefix from its dependency closure

For a split *after* line 850,000,000 the accounting below uses the
original ID of every record. The prefix contains the header. Each
independent stream has its own header. The last row includes
the records reused from the prefix.

| Region | Lines | Name rows | Level rows | Expressions | Declarations |
| --- | ---: | ---: | ---: | ---: | ---: |
| Literal prefix A | 850,000,000 | 10,839,258 | 22,633 | 837,812,422 | 1,325,686 |
| Original suffix alone | 864,615,667 | 9,674,892 | 925 | 853,950,617 | 989,233 |
| Imported prefix of B | 33,236,932 | 903,968 | 9,195 | 32,164,902 | 158,866 |
| B including imports | 897,852,599 | 10,578,860 | 10,120 | 886,115,519 | 1,148,099 |

A and the original suffix partition all 1,714,615,667 lines. Counting
A and B as disjoint would count 158,866 declarations twice. Lane 31
is the *closure* of the prefix declarations. It omits 18 names and
2,812 expressions present in the literal prefix. For a check of the
literal bytes use the full prefix. In lane 33 every ID after the split
survives in its original table. Of the 158,866 imported declarations,
47,151 retain their records and **111,715 require a checked theorem
producer**. Both parts meet the strict expression row budget. The
budget alone cannot establish that they fit the internal arenas.

There are 2,388 requested theorems in A and 1,470 in the original suffix.
Of the first group, 2,278 are imported by signature into B. In
`receipts/physical-partition.json` these counts follow from re-reading
every membership run and the target ledger, using the literal table
boundaries. The ordinary comparison of an axiomized suffix cannot
serve as evidence that its imported proofs were checked.

### Replay the literal prefix

The unmodified checker accepted the **first 1,325,686 declarations**
in their original 850,000,000 lines. A separate reader recovered the
same prefix digest and declaration count. All 2,388 requested
declarations located in this prefix are present. This invocation
checks the solution up to the split. It does not compare any
challenge statement.

| Measurement for this run | Value |
| --- | ---: |
| Input bytes | 48,449,545,391 |
| Expression rows | 837,812,422 |
| Expression nodes reported after parsing | 838,281,686 |
| Parser time in seconds | 3,037.320 |
| Check time in seconds, three workers | 4,764.750 |
| Maximum resident set in KiB | 29,257,632 |
| Exit status | 0 |

The measured run supplied an immutable, complete file view over a
stream. A portable alternative uses a temporary file of 48.45 GB.
Make sure the selected output directory can hold **one** part at a
time. The commands below assume a fresh directory, a verified archive
and Bash. They allow only the expected early pipe closure after
`head` has enough rows. The digest check covers the last newline too.

```bash
(
  set -euo pipefail
  prefix=$(mktemp "$OUT/prefix.XXXXXXXX.ndjson")
  set +e
  zstd -dc "$SFILE" | head -n 850000000 > "$prefix"
  rc=("${PIPESTATUS[@]}")
  set -e
  case "${rc[*]}" in "141 0"|"0 0") ;; *) exit 1 ;; esac
  a=3a4d45e06bb16dd9c99998392c9deb5c2e8a8c36b9118e5ee6d1fbe9a7014943
  test "$(wc -c < "$prefix")" -eq 48449545391
  check_pin "$a" "$prefix"
  chmod 400 "$prefix"
  "$CR" --verified --jobs=3 --progress=60s "$prefix" \
    > "$OUT/prefix.out" 2> "$OUT/prefix.err"
  check_pin "$a" "$prefix"
  grep -Fx 'con-ron: accepted 1325686 declarations (--verified)' "$OUT/prefix.out"
  unlink "$prefix"
)
```

The digest provides an integrity check against the published
measurement. The checker must read the same bytes from beginning to
end. Use a private, trusted directory and deny other writers during
the run. A pair of hashes before and after a run cannot rule out a
transient change.

### Extract the complete import block of B

The first 33,236,932 rows of B include its header and **all** the
material it reuses from A. The 111,715 obligations have 111,715
distinct names and 107,520 distinct source type IDs. In two separate
passes the boundary records agreed on every source position, name,
parameter count and type and signature digest. We recomputed the
dense addresses of every distinct name and type from the plan. Of
the 2,278 requested theorems imported by B, 337 correspond to
direct holes in the challenge. These are counts within existing
sets. No extra entries are added to the comparator.

<details>
<summary>Reconstruct the size of B and the signature commitments</summary>

There is a useful independent check on the change in size. For each
table and each positive decimal power $p=10,100,\ldots,10^9$, find the
least retained input ID $t_p$ with dense ID at least $p$. Use infinity
if none exists. Strict order on the selected set implies that an
occurrence of a retained ID $i$ loses one digit for each $p$ such that
$i \ge p$ and $i < t_p$. This includes the ID defining the record.
For the implicit zero in the first two tables the saving is zero.
Leave numeric literals, binder fields and all punctuation untouched.

| Table in the new part of B | ID occurrences | Digits saved | Of these, digits saved on the IDs defining records |
| --- | ---: | ---: | ---: |
| Names | 88,123,156 | 30,615,351 | 9,192,062 |
| Universe levels | 432,019 | 5,161 | 804 |
| Expressions | 2,563,133,485 | 1,985,012,598 | 759,598,137 |

Summing over the original suffix gives
**51,291,788,155 − 2,015,633,110 + 1,772,553,480 = 51,048,708,525**
bytes after adding the import block. The independent count agreed at
all 87 interval ends and all 30 suffix module ends. See
`suffix_accounting` in [the observations](OBSERVATIONS.json).
The calculation predicts the length. The streaming comparison above
also tests every byte.

A second pass reconstructed the commitments of all 111,715 source
theorems. The ordered parameter lists have 138,713 entries referring
to 116 distinct source names. Both the type and the signature digest
agreed with the two recorded columns for each theorem. To reproduce
the fingerprints for these compact NDJSON records, use the numeric
values of `enum Space`, `enum Kind` and `enum Role` in
`ndjson_cone_slicer.c`. Find it under `c99/` in the standalone package
or `certificates/ndjson-slicer/c99/` in the proofs repository.
The numbering in each enum begins with zero. Use raw SHA-256 digests, ASCII tags without a trailing
zero byte and unsigned little-endian eight-byte lengths.

1. For the two implicit zeros use the digests of `name:0` and `univ:0`,
   respectively. Expression zero is an ordinary node.
2. Visit nodes in wire order. Start a node hash with `node1` followed
   by the space and kind as one byte each. Split the compact row
   *without LF* at each decimal ID field recognized by the reader.
   Include every intervening byte string, including the first and last,
   prefixed by its byte length. Between consecutive strings include the
   role byte. For a reference follow it by the referenced node digest.
   For an ID defining this row (`NID`, `LID`, `EID`) include only the
   role byte. Consequently a pure renumbering changes no such digest.
   A constant occurrence commits to its name and universe arguments.
   Its defining declaration must be checked separately.
3. For each imported theorem hash `interface1`, its name digest, its
   parameter count, the parameter name digests **in order**, and the
   type digest. Concatenate type and signature digests for each theorem
   in original order. Hashing this sequence of 64-byte pairs gives
   `6d6df09cb7ec9d710a76de56d6c3d1259bab5f2538be1599494618015c7952cd`.

This is a serialization check for a fixed format. Even a change in
spacing can affect it. A matching commitment assumes the integrity of
the hash function, the interpretation of ID fields and the expected
digest. The proof terms still require a producer check.

</details>

The following optional diagnostic uses an additional 1,772,553,480
bytes of disk. The first command reads the entire solution. It keeps
the leading part of B and drains the rest to complete all reference
and digest checks. To retain the **literal** prefix from the previous
example, replace its final `unlink` with `printf '%s\n' "$prefix"`.
Set `PREFIX_A` to the absolute path it printed. A prefix file and this import block occupy about 50.22
GB together.

<details>
<summary>Check the import block against A with the NDJSON reader</summary>

```bash
(
  set -euo pipefail
  : "${PREFIX_A:?set PREFIX_A to the retained 850-million-line file}"
  a=3a4d45e06bb16dd9c99998392c9deb5c2e8a8c36b9118e5ee6d1fbe9a7014943
  h=79d5cdf86a168890f5edc93658ce3ce001b14a644ba62ec75b176a3296742301
  check_pin "$a" "$PREFIX_A"
  block=$(mktemp "$OUT/imports.XXXXXXXX.ndjson")
  zstd -dc "$SFILE" |
    "$SLICE" --slice "$OUT/solution.ndp" 33 --allow-cuts 2> "$OUT/b-ledger.json" |
    (head -c 1772553480 > "$block" && cat > /dev/null)
  jq -e --arg src "$SO" '
    .source_sha256==$src and .lines==897852599 and .bytes==51048708525
    and .sha256=="adc4dcfc99a2c7bdfa39f0faa229593f8745b59930757ed7ca908505dd6af8c0"
  ' "$OUT/b-ledger.json"
  check_pin "$h" "$block"
  test "$(wc -l < "$block")" -eq 33236932
  chmod 400 "$block"
  "$CR" --verified --jobs=3 --compare "$block" "$PREFIX_A" \
    > "$OUT/import.out" 2> "$OUT/import.err"
  check_pin "$a" "$PREFIX_A"
  check_pin "$h" "$block"
  unlink "$block"
)
```

</details>

This orders the import block as the **challenge** and A as the
solution. Check the names and statement locations of the 111,715
justifications. Comparing a list of types in isolation could omit
required definitions. Even a successful comparison here leaves
989,233 new declarations for the suffix checker. This is a replay
procedure. The measured verdicts are listed separately below.

### Recover the challenge obligations

The challenge admits a smaller experiment. Keep the first million
rows as a shared starting interval, then request the types of either
the 516 direct holes or all 3,858 requested theorems. In both cases
the closure includes the **same 14,167 theorem obligations**. This
is a property of the measured input. There is no general reason for
two sets of requested names to yield the same closure.

The two bits below belong to a new plan. Bit 0 starts from the direct
holes and bit 1 starts from the whole list. `@1-1000000` selects
declarations in the indicated interval along with their dependencies.
Rows 999,988 through 1,000,000 contain no further declaration. The
sort orders selectors by their original declaration number.

<details>
<summary>Rebuild and check the two challenge selections</summary>

```bash
jq -er '.theorem_names|select(length==3858 and (unique|length)==3858)[]' \
  "$COMPARATOR" > "$OUT/interface.names"
LC_ALL=C sort -k2,2n "$PKG/receipts/challenge-locator.tsv" > "$OUT/by-ordinal.tsv"
LC_ALL=C awk -F'\t' -v OFS=' ' '
  BEGIN {print 0,"1000000:19844093","@1-1000000"
         print 1,"1000000:19844093","@1-1000000"}
  NR==FNR {if (NF!=1) exit 1; q[FNR]=$0; next}
  FNR==1 {if ($1!="index") exit 1; next}
  {
    if (NF!=6 || !($1 in q) || ($1 in seen) || $6!~/^[01]$/) exit 1
    seen[$1]=1
    if ($6==1) {print 0,"1000000:19844093",q[$1]; n++}
    print 1,"1000000:19844093",q[$1]
  }
  END {if(n!=516 || FNR!=3859) exit 1}
' "$OUT/interface.names" "$OUT/by-ordinal.tsv" > "$OUT/interface.requests"
check_pin fbb49c5fbcb95ea7430c6412f2a47670ca08b978deac3f202132281ac70f360c \
  "$OUT/interface.requests"
zstd -dc "$CFILE" | "$SLICE" --plan "$OUT/interface.requests" \
  > "$OUT/interface.ndp" 2> "$OUT/interface-plan.json"
check_pin 9f15fe17ec0948031a172f62808faec5750c3804090ad8aef7bca50ee9f12c68 \
  "$OUT/interface.ndp"
for lane in 0 1; do
  zstd -dc "$CFILE" |
    "$SLICE" --audit "$OUT/interface.ndp" "$lane" --allow-cuts \
    > "$OUT/interface-$lane.json"
  jq -e --arg h "$CH" '
    .source_sha256==$h and .lines==3548347 and .bytes==193211012
    and .decls==38591 and .stubs==14167 and .theorems==7481
    and .sha256=="3fdc3ae7d615304621ce48ba3628a2d4634e35d098c6fb9cfff4aded55071aa4"
  ' "$OUT/interface-$lane.json"
done
```

</details>

Both portable planners produced the same plan bytes. We also compared
the C output of bit 0 with the Rust output of bit 1, byte for byte
through end of file. Both have 193,211,012 bytes, 38,591 declarations,
7,481 retained theorem bodies and 14,167 typed obligations. This
two-bit experiment covers a subset of the challenge. Continue to use
the 31-lane plan to check full coverage.

In the native module experiment the shared part (`Core`) contains
11,357 declarations. The next 27,234 (`Surface`) consist of 11,599
definitions, 1,420 inductive records, 48 opaque constants and the
14,167 obligations. The last 75,787 (`Challenge`) complete the total
of 114,378. The checker reported each assumed name in the local
comparison. The theorem names partition as follows.

| Class | Count |
| --- | ---: |
| Requested theorem with a direct hole | 516 |
| Other requested theorem | 3,342 |
| Additional theorem required by the interface | 10,309 |

The local `--module --compare Challenge Surface` run returned 0 **with
those 27,234 declarations supplied as context**. Every provider still
needs its own evidence. The 10,309 auxiliary obligations in this
experiment differ from the 19 extra requested names in the 31-lane
construction. Those 19 are already included in the 3,858.

### Compare the 3,858 requested signatures

Number the requests from 1, using the same index on both locator
files. In every pair the declared name and the ordered list of
universe parameters agree. Compare the type trees at those positions,
resolving references separately in the two exports. There is a
measurable difference between retaining the binder annotations in
the wire format and comparing only the fields read by the
[expression reader](https://github.com/leanprover/con-ron/blob/45af676e734c2abdf6d3178f86bdf945b701b963/crates/con-ron-core/src/frontend/export_c.rs#L435-L659).

| Differences between the two type trees | All requests | Among the 516 direct holes |
| --- | ---: | ---: |
| None | 940 | 70 |
| Binder display names alone | 2,884 | 442 |
| `forallE.binderInfo` alone | 2 | 0 |
| Both | 32 | 4 |
| **Total** | **3,858** | **516** |

Keep numeric name components distinct from string components. Match
the constructors, the ordered children and the scalar data, including
de Bruijn indices, literal values and projection indices. Traverse the
pair of trees starting at the two type roots. Revisit a pair of nodes
only once, even when it occurs in several requests. For each pair
record any change of binder name or attribute, then take the union
of these differences over the children. An alteration to any other
field would invalidate this four-row classification.

Two independent comparisons of the projected data gave the same
classification for every request. One assigned the same number to
equal constructor tuples in both exports. The other walked pairs of
original IDs. Removing display names gave **3,824** exact matches.
Ignoring the binder attributes as the reader does gave **3,858**.
The 34 remaining differences after the first step occur at 40
distinct pairs of universal quantifiers. In the direct-hole subset
the four affected indices are `17, 21, 22, 1380`. The three common
source axioms matched with all annotations retained. They are outside
the request count.

This observation concerns syntax. It neither checks a proof body
nor shows that the constants referenced by a type have the same
definitions. The comparison with the checked providers supplies a
separate test of the environment.

<details>
<summary>Recover the comparison table by index from the recorded observations</summary>

The four rows above have codes 0 through 3 in order. In the table
below, `levels` accompanies `exact`, `anonymous_levels` accompanies
`anonymous` and `parser_levels` accompanies `parser`. These columns
allow renaming of universe parameters. The columns in each pair agree
because the parameters already matched in order. The expected totals
are `940 3824 3858 516`. This command checks the recorded
classification against the locator order and the table digest.
The second table gives the original row of each theorem declaration in
both files. An independent comparison that also omitted only the
annotations gave the same 3,858 rows, names and classes, including the
four direct cases above. Recomputing the classification itself
requires the two type trees.

```bash
(
  set -euo pipefail
  src=$ROOT/docs/OBSERVATIONS.json
  jq -er '.statement_shapes.by_ordinal | select(test("^[0123]{3858}$"))' \
    "$src" > "$OUT/type-codes"
  LC_ALL=C awk -F '\t' '
    NR==FNR {codes=$0; next}
    FNR==1 {
      OFS="\t"
      print "index","exact","levels","anonymous","anonymous_levels","parser","parser_levels","direct"
      next
    }
    {
      i=FNR-1
      if (NF!=6 || $1!=i || $6!~/^[01]$/ || i>3858) exit 1
      code=substr(codes,i,1)+0
      x=(code==0); y=(code<=1)
      print i,x,x,y,y,1,1,$6
    }
    END {if (i!=3858) exit 1}
  ' "$OUT/type-codes" "$PKG/receipts/challenge-locator.tsv" > "$OUT/types.tsv"
  expected=$(jq -er '.statement_shapes.ordinal_tsv_sha256' "$src")
  printf '%s  %s\n' "$expected" "$OUT/types.tsv" | sha256sum --check
  awk -F '\t' 'NR>1 {e+=$2; a+=$4; p+=$6; d+=$8}
    END {print e,a,p,d}' "$OUT/types.tsv"
  paste "$PKG/receipts/challenge-locator.tsv" "$PKG/receipts/solution-locator.tsv" |
    LC_ALL=C awk -F '\t' '
      NR==FNR {codes=$0; next}
      FNR==1 {
        OFS="\t"; split("exact display annotation both",t," ")
        print "ordinal","direct","challenge_row","solution_row","difference"
        next
      }
      {
        if (NF!=11 || $1!=FNR-1 || $7!=$1) exit 1
        print $1,$6,$3,$9,t[1+substr(codes,$1,1)]
      }
    ' "$OUT/type-codes" - > "$OUT/type-locations.tsv"
  expected=$(jq -er '.statement_shapes.ordinal_with_rows_sha256' "$src")
  printf '%s  %s\n' "$expected" "$OUT/type-locations.tsv" | sha256sum --check
)
```

</details>

## Reference measurements

The first lane number in each row is the paired request. The second
number selects the original single root in both main plans. The counts
refer to the **single root**, before interning. The application column
counts serialized rows, with no deduction for possible sharing. The
headline order is the order of the reproducibility requests, independent
of a theorem's position in the comparator.

| No. | Lanes | Theorem | Challenge expressions | Solution declarations | Solution expressions | Solution applications |
| ---: | ---: | --- | ---: | ---: | ---: | ---: |
| 1 | 0 / 35 | `Results.genericTempered` | 4,503,515 | 196,844 | 66,502,843 | 60,106,634 |
| 2 | 1 / 36 | `Results.arthurForm` | 4,043,989 | 197,008 | 65,941,173 | 59,547,743 |
| 3 | 2 / 37 | `Results.p_curvature_theorem` | 3,821,368 | 214,116 | 65,990,471 | 59,085,649 |
| 4 | 3 / 38 | `Results.points_are_zeros_definition` | 6,863,836 | 163,270 | 51,865,006 | 46,387,454 |
| 5 | 4 / 39 | `Results.shtukas_definition` | 6,952,779 | 221,906 | 75,613,898 | 67,877,068 |
| 6 | 5 / 40 | `Results.periodRings` | 4,686,318 | 67,206 | 12,956,049 | 11,427,896 |
| 7 | 6 / 41 | `Results.section_conjecture_theorem` | 11,020,070 | 2,211,676 | 1,617,991,704 | 1,490,445,993 |
| 8 | 7 / 42 | `Results.riemann_hypothesis_standard_and_pairs` | 7,976,690 | 1,763,643 | 1,240,967,365 | 1,143,976,608 |
| 9 | 8 / 43 | `Results.ramanujan_selberg` | 7,199,477 | 1,767,791 | 1,243,509,814 | 1,146,277,425 |
| 10 | 9 / 44 | `Results.ramanujan` | 7,199,468 | 1,767,792 | 1,243,509,815 | 1,146,277,425 |
| 11 | 10 / 45 | `Results.arithmetic_representations_de_rham` | 6,193,234 | 1,764,556 | 1,241,475,552 | 1,144,439,491 |
| 12 | 11 / 46 | `Results.eigenvalue_one_quarter_implies_artin` | 9,033,605 | 1,768,506 | 1,243,975,127 | 1,146,700,172 |
| 13 | 12 / 47 | `Results.artin_type_implies_artin` | 6,324,016 | 1,763,232 | 1,240,912,912 | 1,143,941,745 |
| 14 | 13 / 48 | `Results.weight_monodromy_theorem` | 12,382,554 | 1,764,379 | 1,241,485,930 | 1,144,470,403 |
| 15 | 14 / 49 | `Results.purity_and_riemann_hypothesis` | 7,748,221 | 1,750,277 | 1,235,110,761 | 1,138,645,815 |
| 16 | 15 / 50 | `Results.base_change_induction_strong_artin` | 7,069,549 | 1,763,643 | 1,240,967,355 | 1,143,976,587 |
| 17 | 16 / 51 | `Results.cusp_forms_are_covers` | 7,118,091 | 1,741,625 | 1,230,096,703 | 1,133,981,669 |
| 18 | 17 / 52 | `Results.weights_zero_one_iff_abelian_varieties` | 12,467,566 | 1,844,325 | 1,290,127,726 | 1,189,246,533 |
| 19 | 18 / 53 | `Results.galois_to_automorphic` | 12,551,145 | 1,753,030 | 1,237,135,863 | 1,140,492,384 |
| 20 | 19 / 54 | `Results.riemann_hypothesis_automorphic_and_sato_tate` | 12,079,185 | 1,753,757 | 1,238,776,886 | 1,141,994,555 |
| 21 | 20 / 55 | `Results.automorphic_to_galois` | 6,601,903 | 1,761,657 | 1,242,439,399 | 1,145,316,165 |
| 22 | 21 / 56 | `Results.eigenvalueOneQuarter` | 9,739,917 | 1,768,867 | 1,244,310,799 | 1,147,009,939 |
| 23 | 22 / 57 | `Results.grandRiemann` | 14,367,917 | 1,767,246 | 1,244,522,927 | 1,147,218,326 |
| 24 | 23 / 58 | `Results.cusp_forms_equiv_irreducible_representations` | 7,501,575 | 1,752,665 | 1,237,338,859 | 1,140,687,178 |
| 25 | 24 / 59 | `Results.hasse_weil_smooth_proper` | 12,893,448 | 1,766,005 | 1,244,364,447 | 1,147,182,461 |
| 26 | 25 / 60 | `Results.words` | 12,551,464 | 1,765,581 | 1,242,080,246 | 1,144,991,488 |
| 27 | 26 / 61 | `Results.automorphyOfMotives` | 13,001,952 | 1,770,624 | 1,247,329,062 | 1,149,871,855 |
| 28 | 27 / 62 | `Results.functoriality_all_representations` | 8,316,466 | 1,754,676 | 1,240,221,699 | 1,143,297,089 |
| 29 | 28 / 63 | `Results.riemannForMotives` | 13,186,887 | 1,772,446 | 1,248,237,440 | 1,150,686,197 |

Inspect any single-root count, for instance the sixth, without loading
the export again.

```bash
"$SLICE" --summary "$OUT/solution.ndp" 40
```

The canonical challenge output for every headline was checked against a
separate implementation, including SHA-256, byte length, line count,
names, levels, expressions, declarations and axiom count. The reader can
repeat an individual hash check as follows.

```bash
zstd -dc "$CFILE" | "$SLICE" --audit "$OUT/challenge.ndp" 0 --canonical \
  > "$OUT/headline-one.json"
jq -e '.sha256=="2761355e7786ea3fb7748c55d829d34bafc6812725dcd94fb8d62766fa9bf900"' \
  "$OUT/headline-one.json"
```

## Record of the independent checks

### The composed result

The stock checker distributed with Lean 4.37.1 returned zero for
**127 judgments**. The first accepted the literal prefix. Of the 126
native judgments, six compare the terminal questions listed below.
Two graph inspections and one command listing add three successful
diagnostics, giving **130 invocations**. The smaller NDJSON examples,
controls and per-cone trials are separate experiments.

| Input or comparison | Successful calls | What was checked |
| --- | ---: | --- |
| Original prefix A | 1 | 1,325,686 solution declarations in one NDJSON process |
| `Core` and the 59 full producers | 60 | 2,314,919 original declaration groups, once each in their own module |
| `Statement` against its producer | 59 | 2,303,562 declaration groups beyond `Core`, including 1,887,987 theorems |
| `Challenge` against `Surface` | 1 | 75,787 local declarations, with 11,357 shared and 27,234 supplied in context |
| Boundary and challenge questions against solution producers | 6 | Full answers in the following table |

The prefix count overlaps the first 30 modules. Count the 11,357
declarations in `Core`, the 1,314,329 new declarations in the next 29
modules, and the 989,233 new declarations in the last 30. The sum is
2,314,919. It includes 1,895,468 theorem declarations and the three
original solution axioms `propext`, `Quot.sound` and `Classical.choice`.
The challenge also contains `sorryAx`. That extra axiom is absent
from the solution. The axiom-free result for the slicing proof has
a different subject.

| Question | Last producer | Entries | Theorem answers | Computational matches | Axiom answers | Exit |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| `Boundary` | `Sol029` | 111,715 | 111,715 | 0 | 0 | 0 |
| `Signed` | `Sol029` | 147,521 | 111,715 | 35,806 | 0 | 0 |
| `Frontier` | `Sol029` | 147,521 | 111,715 | 35,806 | 0 | 0 |
| `Surface` | `Sol059` | 27,234 | 14,167 | 13,067 | 0 | 0 |
| `Targets` | `Sol059` | 3,858 | 3,858 | 0 | 0 | 0 |
| `Directs` | `Sol059` | 516 | 516 | 0 | 0 | 0 |

There are two distinct uses of assumptions in this calculation.
The challenge reads `Surface` in a context containing 14,167 theorem
signatures. The check of `Challenge` by itself therefore does not
supply their proofs. The separate comparison of `Surface` with the
solution and the checks of the full producers supply those answers.
Likewise `Boundary` checks just the 111,715 theorem imports.
`Signed` and `Frontier` also check the computational part of that
interface. Every one of the six comparisons reported zero local
declarations to check, as every requested item had an identified
provider. A zero local count alone proves no such correspondence.

We reconstructed the membership of all six reports from the
original record positions and declaration names. The 438,365 answer
occurrences reduce to 152,302 distinct lines. Each occurs in exactly
one producer comparison. No requested name or boundary obligation
is outstanding. The [transcript audit](#check-the-saved-transcripts)
and [request table](#match-each-request-to-its-producer) give direct
ways to check these counts.

The source and the 59 `Statement` reports also agree in order, even
within a single producer and role. We compared the sequence of
2,303,562 declaration heads, using the role and a digest of the
structured name. Independently, the sequence of six-bit membership
masks, including zero masks, matches the original positions. The
encoding and per-module digests are in `identity_checks.producer_order`
in [the observations](OBSERVATIONS.json). Swapping two same-role
answers leaves all role totals unchanged. Five such transpositions
were detected by this order check.

The [machine-readable record](OBSERVATIONS.json) includes the
aggregate verdict and the SHA-256 digests of the individual reports.
The following commands recover the aggregate in its original JSON
representation with the usual two-space indentation.

```bash
jq --indent 2 '.whole_export.result' "$ROOT/docs/OBSERVATIONS.json" > "$OUT/result.json"
check_pin 4c3c2f427efedaa8cbb2cad32fe196f3d4bbb8e3bbb97abd5dfa477c4e82c4fe "$OUT/result.json"
jq -e '
  .status=="PASS" and .verified and .checker.verified_mode and
  .checker.essential_calls==127 and .checker.all_exit_zero and
  .verified_declarations==2314919 and .verified_theorems==3858 and
  .direct_holes==516 and .cut.discharged_by_actual_theorems==111715 and
  (.unresolved | all(.==0)) and (.terminal_results | length)==6 and
  (.terminal_results | all(.exit_code==0 and .axiom_answers==0)) and
  .assumptions.requires_correct_data_translation and
  (.assumptions.single_arena_run | not)' "$OUT/result.json"
```

These commands verify the identity and stated scope of a record.
Rechecking proofs requires the inputs and commands below. The checker
ran on individual immutable views. The composition uses the source
mapping, the correspondence of computational bodies and the absence
of circular justification. A single `--modular` check of the full
library and a standalone NDJSON acceptance of B are outside the claim.

### Standalone selections and their comparisons

The [small examples and controls](#a-fully-checked-small-example)
establish the direction of comparison. The following measurements concern
pairs of selections from the **original** challenge and solution. The
checker was the unmodified `con-ron` distributed with Lean 4.37.1.
Each row has two exit codes, first for the solution with `--verified`,
then for the challenge with `--verified --compare` against that solution.
A zero means acceptance. The last column before the codes counts the
distinct axioms justified by that comparison. For every headline row
shown, the same pair also passed the two separate `con-leche` checks.

| Input | Challenge declarations | Solution declarations | Justified | Exits |
| --- | ---: | ---: | ---: | ---: |
| `Results.genericTempered` | 41,958 | 196,844 | 3 | 0 / 0 |
| `Results.arthurForm` | 37,662 | 197,008 | 3 | 0 / 0 |
| `Results.p_curvature_theorem` | 29,033 | 214,116 | 1 | 0 / 0 |
| `Results.points_are_zeros_definition` | 55,834 | 163,270 | 55 | 0 / 0 |
| `Results.shtukas_definition` | 57,047 | 221,906 | 234 | 0 / 0 |
| `Results.periodRings` | 42,416 | 67,206 | 52 | 0 / 0 |
| 19 additional roots | 48,628 | 78,828 | 133 | 0 / 0 |
| Residuals | 412 | 406 | 0 | 0 / 0 |

Across the rows above, the union in original ID space contains
**85,124 challenge declarations and 362,550 solution
declarations**. It locates 1,335 comparator entries on the
challenge side and 1,833 on the solution side. Comparison
justified **309 distinct direct holes**. For every row, we
compared the exact list of names printed by the checker with the
direct holes in that selection. Duplicates would have failed the test.
The six headline comparisons report 348 names with multiplicity,
or 292 distinct names. Of the 133 in the additional selection, 116
already occur in that set, leaving 17 new names. The residual comparison
adds none. The digest of the 309 distinct names in sorted order, one
UTF-8 name and one LF per line, is
`3fe4b3931522dc1af45d091e8b1a914f2b2b18031581cb617f0874bd1fd2168a`.
The counts concern records in separate accepted inputs. They give no
joint verdict for their union.

The reference pairs use the published per-theorem numbering. In those
files level zero is implicit and the next level ID is 2. The two
portable hosts use dense positive IDs from 1. Compare membership first.
Compare byte digests only within the same numbering convention. The
additional and residual selections below use dense numbering. We
cross-checked the 19-root selection with a second emitter on both sides.
The indexed producer authenticated its index separately before skipping
unused frames of the residual solution. In the accepted dense runs the
solution digest observed at each checker matched the emitted bytes.
The two portable hosts reproduced the challenge hashes independently.

**Reading the digests.** The original `receipts/checker-runs.json`
preserves the first two headline receipts. In that ledger
`reference_challenge_sha256` identifies the source `Challenge.lean`
(`7192667d9446d5714487fb3907e57df3184e74b949f0810ab0477fc7f0b54e1d`).
It does not identify a per-theorem NDJSON file. In the accompanying
`docs/OBSERVATIONS.json` the fields `challenge_definition_sha256`,
`challenge_ndjson_sha256` and `solution_ndjson_sha256` distinguish
these roles. The updated table uses complete comparison logs. For
the fourth, fifth and sixth headline rows the short JSON text fields
are excerpts. The corresponding `con-ron` standard outputs contain
4,504, 19,452 and 3,928 bytes. The 55, 234 and 52 names were read from
those complete outputs. Five pairs also match previously submitted
solution digests. The sixth has a separate [level-numbering check](#reproduce-the-alternate-level-numbering-for-this-pair).
The output pins in the following procedure refer to **dense** files.
Both pairs have authenticated input records. Run
from the same shell as `emit_part` above. Each call reads the original
archives one at a time. When disk is limited, retain one pair and its
results at a time.

```bash
replay_pair() {
  local lane=$1 name=$2 challenge_pin=$3 solution_pin=$4
  emit_part challenge "$CFILE" "$lane" "$CH" "$name-challenge"
  check_pin "$challenge_pin" "$OUT/$name-challenge.ndjson"
  emit_part solution "$SFILE" "$lane" "$SO" "$name-solution"
  check_pin "$solution_pin" "$OUT/$name-solution.ndjson"
  "$CR" --verified --jobs=1 "$OUT/$name-solution.ndjson" \
    > "$OUT/$name-verified.log"
  "$CR" --verified --jobs=1 --compare "$OUT/$name-challenge.ndjson" \
    "$OUT/$name-solution.ndjson" > "$OUT/$name-comparison.log"
  cat "$OUT/$name-verified.log" "$OUT/$name-comparison.log"
}
replay_pair 29 extra \
  34a66d630408ae382432c775a851814296ff2e3ad2cec9ee916107c92b046e7d \
  542277d1b35a828f17034b1023c3caa7ac96733aabda5bd48ede5933af495831
replay_pair 30 residual \
  17ba2b009ca392e29e471c0ceead518f1ffbdc6a3c84b316709dcb75a30a1a7a \
  c0a81cf7cfc35d4e8e01948a56d5191bcbcd6e1dae2f2def2f7a0a526fbda329
```

### Count a union without double counting

The six smaller headline cones together with lanes 29 and 30 contain
**85,124 challenge and 362,550 solution declarations**. They include
1,335 challenge and 1,833 solution comparator positions. Of the 133
direct holes in lane 29, 116 occur in the first six cones. The remaining
17 bring that union to **309** of the 516 direct holes. The following
commands check these *selection* counts independently of the exit codes
above. Keeping the positions as hexadecimal text avoids rounding a
64-bit mask through a floating-point JSON number.

```bash
selection=0,1,2,3,4,5,29,30
for side in challenge solution
do
  "$SLICE" --summary "$OUT/$side.ndp" "$selection" > "$OUT/$side-eight.json"
  jq -e --arg side "$side" '
    .lanes=="000000006000003f" and .cut==0 and
    (if $side=="challenge" then (.decls==85124 and .exprs==12069312)
     else (.decls==362550 and .exprs==158280380) end)' "$OUT/$side-eight.json"
  LC_ALL=C awk -F '\t' -v side="$side" '
    function nib(x) {return index("0123456789abcdef",x)-1}
    NR==1 {next}
    {
      if ($1!=NR-1 || length($5)!=16 || $5~/[^0-9a-f]/) {bad=1; exit}
      lo=(nib(substr($5,15,1))%4 || nib(substr($5,16,1)))
      a=int(nib(substr($5,9,1))/2)%2
      b=int(nib(substr($5,9,1))/4)%2
      if (lo || a || b) {names++; direct+=$6}
      if (a && !lo) add+=$6
    }
    END {
      if (bad || NR!=3859) exit 1
      print side,names,direct+0,add+0
      if (side=="challenge") exit !(names==1335 && direct==309 && add==17)
      exit !(names==1833)
    }' "$PKG/receipts/$side-locator.tsv"
done
```

The machine-readable arithmetic checks are in
`receipts/implementation.json`. The plan and target records are in
`receipts/challenge.json` and `receipts/solution.json`.
`receipts/examples.json` gives the two small examples. Their positive
and negative controls are independent of these production measurements.

### Testing a fixed set of module files

The upstream [modular model](https://github.com/leanprover/con-ron/blob/45af676e734c2abdf6d3178f86bdf945b701b963/OVERVIEW.md#L690-L735)
and its [solution and comparison theorems](https://github.com/leanprover/con-ron/blob/45af676e734c2abdf6d3178f86bdf945b701b963/proof/ConRon/MainTheorem/Stages.lean#L2214-L2271)
require one consistent file system snapshot. An importer's view may
differ from the private view of the same module. All workers must still
read from the same immutable collection of files. Changing files between
workers leaves that premise unmet.

We tested this distinction with a separate data-only conversion of
the **first 1,000,000 solution lines**. Four proof modules contained
3,470, 2,794, 2,622 and 2,471 declaration groups. These groups account
for 12,301 constant records, including 7,481 theorems. All four were
converted without running source from the export. For each module
`Lean.saveModuleDataParts` serialized three parts from one collection of
constants. We set `isModule=true`. An ordinary import in this chain had
`isExported=true` and `importAll=false`.

* The private part contained the original constant records, with the
  original theorem proof terms. The exported and server views presented
  each theorem by a safe signature with identical name, level parameters
  and type. All other constants retained their complete records.
* The checker has an explicit [refinement test](https://github.com/leanprover/con-ron/blob/45af676e734c2abdf6d3178f86bdf945b701b963/crates/con-ron-core/src/frontend/olean/module.rs#L164-L184)
  for this relation. A private worker must check the proof. A consumer
  may report that a hole was justified by a producer's exported axiom.
  Such a report alone cannot establish that the producer has a proof.
* An empty fifth module imported the last proof module. An artificial
  challenge held a single obligation for the original first theorem.
  Both graphs were acyclic. The complete solution run accepted five
  modules. The comparison accepted six. Changing proof values in the
  first producer made both combined runs reject. An isolated comparison
  of the consumer still exited successfully.
* A smaller independent fixture tested a wrong signature and a cycle.
  Both were rejected. A private module containing a bare nonstandard
  axiom yielded a decline. See `receipts/module-controls.json` for
  file hashes, exit codes and the precise extent of the controls.

For a **prepared** module directory, use the following interface. Set
`MODULES`, `SOLUTION_ROOT` and `CHALLENGE_ROOT` to that directory and the
two logical root names. A module library requires its own mapping to the
source export. The NDJSON slicer emits no `.olean` files. The check of
the graph uses `--check-graph` on its own.

```bash
(
  cd "$MODULES"
  sha256sum -c "$MANIFEST"
  opts=(--verified --jobs=1 --search-path="$MODULES")
  "$CR" "${opts[@]}" --check-graph "$SOLUTION_ROOT"
  "$CR" "${opts[@]}" --check-graph --compare "$CHALLENGE_ROOT" "$SOLUTION_ROOT"
  "$CR" "${opts[@]}" --olean --modular "$SOLUTION_ROOT"
  "$CR" "${opts[@]}" --olean --modular --compare "$CHALLENGE_ROOT" "$SOLUTION_ROOT"
  sha256sum -c "$MANIFEST"
)
```

Use absolute paths and an authenticated `MANIFEST` covering every part.
Prevent writes for the duration of all runs. The two hash checks are
useful diagnostics and cannot detect a file temporarily replaced and
then restored. The million-line control exercises the protocol. It does
not certify a conversion of all 1,714,615,667 lines.

A second trial used a genuine theorem boundary. It ended at line
**999,987**, the last declaration in the first million source rows.
Through that line the two exports have the same 52,776,119 bytes, with
SHA-256 `221c800ef1ec81f474667666dab99417de1dac905894436030aa87763a9ddbb4`.
The remaining 13 rows in the million contain no declarations. The
first 500,000 lines contain 6,264 declarations. The suffix contributes
5,093 new ones. Keeping proofs through row 100,000 in the import region
gave a projection with 3,935 reused declarations, including 1,317
signature obligations. The three common files and twelve solution
files agreed byte for byte with their uncut counterparts.
All 11,357 declarations passed the individual checks. The complete trial
comparison and a separate comparison for the 1,317 obligations each
exited successfully. Those obligations are internal interfaces. Do not
add them to the number of direct holes in the GLN challenge.

#### A visibility check on the 1,317 obligations

The same 999,987-row input permits a more discriminating control. Use
100,000 rows as `Core`. The remaining 9,663 declarations belong to
four producers with 1,776, 2,794, 2,622 and 2,471 declarations.
Of the 1,317 theorem statements in the cut, 472 belong to `Sol001`
and 845 to `Sol002`. In each trial `Frontier` asks `Sol002` for the
same declarations. The first producer is reached by import.

| How the two producers expose the selected proofs | Exit | Theorem answers | Axiom answers |
| --- | ---: | ---: | ---: |
| Private region only | 0 | 845 | 472 |
| Same proof data visible in all three regions | 0 | 1,317 | 0 |
| Single-region file for an incompatible module kind | 1 | — | — |

The first two transcripts differ at exactly the 472 answers from
`Sol001`. Each changes from an axiom to a theorem. The 845 answers
from `Sol002` and the 1,138 computational entries agree line by line.
In the second arrangement, `Signed` and `Frontier` both obtain the
same answers. The separate `Boundary` question lists the same 1,317
theorems. All three comparisons require each answer to come from the
original producer. An exit code alone misses this difference.

In this trial the whole six-module comparison accepted the common
module, the four producers and a comparison module. Each of the 9,663
reported matches beyond `Core` agreed with the original name,
declaration kind and assigned producer. The
[transcript digests](OBSERVATIONS.json) for the controls are under
`visibility_control`.

### Why the provider has to be checked

A separate control isolates the role of the proof. Starting with
100,000 solution lines, append one fresh theorem `BoundaryProbe : True`.
Use `True.intro` in one copy. In a separate snapshot replace that
proof by the literal `0 : Nat`, preserving the statement, name and
universe parameters. Of eight recorded module files, only
`Producer.olean.private` changed. `Claim` asks for `BoundaryProbe : True`.
`Counter` asks for `BoundaryProbe : False`.

| Test in each isolated directory | Correct proof | Ill-typed proof |
| --- | ---: | ---: |
| `--module Producer` | 0 | 1 |
| `--module --compare Claim Producer` | 0 | 0 |
| `--modular --compare Claim Producer` | 0 | 1 |

The two local comparisons printed **identical output**. Each accepted
zero local declarations and identified the theorem by name. Checking
the provider exposed the type mismatch. With the valid producer, the
local comparison against `Counter` also returned 1. These runs used
`--verified --olean` throughout. This test concerns the distinction
between a judgment in context and a judgment of the entire import
graph. It uses no GLN theorem as the changed declaration.

### Replay contract for native consumers

The portable C99 and Rust commands produce NDJSON, a selection plan
and audit records. The native experiment also requires **a separately
supplied and authenticated Lean 4.37.1 module library**. Its serializer,
the library and the source exports are outside this distribution. The
instructions below specify what to supply and how to ask the stock
checker the same questions. Rebuilding the portable readers alone
leaves this prerequisite open.

#### From records to modules

Use the following positions in the original streams. Both the line
and declaration ordinals in this section start at 1. Count an entire
mutual inductive family as one declaration record.

| Source | Physical lines, inclusive | Declaration records | Role |
| --- | ---: | ---: | --- |
| Common prefix, `Core` | 1–1,000,000 | 11,357 | Shared by both exports |
| Remaining A, `Sol001` to `Sol029` | 1,000,001–850,000,000 | 1,314,329 | Original solution proofs before the cut |
| New part of B, `Sol030` to `Sol059` | 850,000,001–1,714,615,667 | 989,233 | Original solution proofs after the cut |
| Challenge beyond `Core` | 1,000,001–19,844,093 | 103,021 | 27,234 supplied by `Surface` and 75,787 local |

For A, put the first producer boundary at row 30,000,000 and then
one every 30,000,000 rows, with a final boundary at 850,000,000.
In B, use 30,000,000-row steps from original row 850,000,000
through original row 1,660,000,000. The file given to the reader
starts with 33,236,932 import rows. At the first ten-million-row
interval crossing *physical* row 850,000,000 of that file, close the
current unit early. The last three boundaries are therefore as follows.

| Producer | Last row in B | Last original row | New declarations |
| --- | ---: | ---: | ---: |
| `Sol057` | 853,236,932 | 1,670,000,000 | 13,142 |
| `Sol058` | 883,236,932 | 1,700,000,000 | 42,301 |
| `Sol059` | 897,852,599 | 1,714,615,667 | 15,517 |

The result is 29 producers in A and 30 in B, plus `Core`.
Bring any live expression across the boundary with its original
meaning. The projections of earlier declarations are dependencies,
so they add nothing to the count of new source records.

There are two related ways to present earlier declarations to B.
The compact form of `Sol030` imports `Frontier`. In the chain with all
earlier declarations it imports `Sol029`. These are different import
lists. Check the conversion of the local declarations in both views
against the same original source interval. Subsequent units import
their immediate predecessor. A change of directory by itself says
nothing about equality of contexts.

The exact compact import contains 158,866 records. Of these, 11,345
belong to `Core`. The other 147,521 comprise the `Frontier` contribution
after the shared part. The complete `Core` contains twelve more
theorems. Their source positions are in `core_overlap` in
[the observation record](OBSERVATIONS.json). Account for these
theorems once when checking A and justify the use of the larger
context by the same lookup conditions as for
[projection](#a-projection-followed-by-context-strengthening).
The compact *challenge* context retains all 11,357 declarations
of `Core`.

**A counting example.** The 30 million original rows of `Sol043`
contain 46,824 individual declarations and 773 inductive groups.
One group at line 1,255,735,699 contains two types, with name IDs
14,906,814 and 14,906,820. Thus 47,597 declaration records give
49,170 constants after counting 774 type names, 798 constructors
and 774 recursors with the individual declarations. The statement
comparison reported 38,308 theorems, 8,513 definitions, 773 inductive
groups and 3 opaque constants. The hash of the two-type row,
including its LF, is
`8ea42eca9fe6722aae5607ef5a6c760a334775bdca7afc1c258c660f3e28d8cf`.

<details>
<summary>Data convention for a reader implementing the native mapping</summary>

Use the Lean **4.37.1** module format for this experiment. Keep
the standalone **4.36.0** proof in its own toolchain. A native reader
must preserve structured names, including numeric components,
de Bruijn indices, literal values, level constructors, declaration
order and every reference. Do not equate strings merely because a
pretty-printer renders them alike. In particular a numeric component
and a string of decimal characters have different tags.

* Build [module data](https://github.com/leanprover/lean4/blob/v4.37.1/src/Lean/Environment.lean#L108-L134)
  with the ordered constant names and contents, no extra names and
  no extension entries. Use [imports](https://github.com/leanprover/lean4/blob/v4.37.1/src/Lean/Setup.lean#L25-L32)
  with `importAll = false`, `isExported = true` and `isMeta = false`.
  Each producer names the predecessor given above. `Core` has no
  imports.
* For a three-part producer use `isModule = true`. Give the public
  and server regions the same statement data. In them replace
  theorem bodies by safe axioms with unchanged names, parameter
  lists and types. Keep all other declarations. The private region
  contains the original data. Use the same ordered names and imports
  in each region. Write and reread the three regions together in
  [public, server, private order](https://github.com/leanprover/lean4/blob/v4.37.1/src/Lean/Environment.lean#L2149-L2170).
  In a statement view use the statement data for all three regions.
  To ask the question `Statement`, expose the statement view of the
  current producer under that name.
* For `Challenge` and `Surface` use single files with
  `isModule = false` and import `Core`. `Challenge` contains **all**
  103,021 records after the common part. The checker identifies
  the 27,234 supplied by `Surface` and checks the remaining 75,787
  locally. The three statement-only questions described below use
  single files with no imports and take their context from the
  solution side of comparison.
* Use the 33,236,932-row initial block of B to construct `Signed`
  and `Frontier`. Both import `Core`. The first 999,197 rows of the
  block account for 11,345 of its 11,357 records. Write only the
  147,521 remaining declarations locally. `Signed` uses one file.
  `Frontier` uses the three-part representation. In the compact chain
  `Sol030` imports this `Frontier`. Use the original predecessors
  through `Sol029` when constructing the answer to either question.
* For readback use [`Expr.equal`](https://github.com/leanprover/lean4/blob/v4.37.1/src/Lean/Expr.lean#L812-L827)
  on the type and, where present, the value and each recursor rule
  body. This stricter check preserves binder names and annotations
  even where a later type comparison can ignore them. Check the
  safety flags, reduction hints, mutual member lists, quotient
  primitive tags, parameter and index counts, constructor names,
  field counts, rule order and the remaining inductive and recursor
  fields. Verify imports, region order, constant order and the
  absence of unaccounted entries. The reference readback compares
  these contents with the planned data. It does not independently
  certify the serializer, its derived lookup indices or the plan
  used to construct the data.

For a concrete check of this convention, the first 63,236,932 rows of
B have 3,422,883,152 bytes. They consist of the import block followed
by 1,650,329,672 bytes of new material for `Sol030`. We checked the
length, LF count and SHA-256 at all three boundaries above. We also
compared separate copies of the six region files for `Frontier` and
the compact `Sol030` byte for byte. All six agreed. The three files
for `Sol030` importing `Sol029` have different hashes, as expected
for a different predecessor. The
[observation record](OBSERVATIONS.json) lists both sets of hashes
under `native_inputs.entry_to_B`.

</details>

#### What a question contains

The input to each of `Directs`, `Targets` and `Boundary` is a list of
statements in an imported environment. It need not be self-contained.
To obtain the question for a given list of source theorem positions,
retain the source header, the theorem names, the ordered parameter
names and the type expressions. Close these selections under *table*
references, including the names of constants in the type expressions.
For this question only, leave the declarations of those constants to
the imported environment. Check where each name is declared.

Read retained rows in source order. Apply dense ranks to reference
fields and to the IDs defining table rows. At a theorem use the compact
JSON form written by `make_axiom` in the reader, with fields `isUnsafe`,
`levelParams`, `name` and `type` in that order. On these inputs we
checked the single self-reference in the original `all` field before
omitting that field and the proof value. End each record with LF.
No standalone solution check should be claimed for these questions.

| Question | Statements | File bytes | Constant and projection uses in types | Distinct names in the question used by types | Distinct names needed from elsewhere |
| --- | ---: | ---: | ---: | ---: | ---: |
| `Directs` | 516 | 2,300,932 | 2,120 | 22 | 1,802 |
| `Targets` | 3,858 | 10,198,188 | 5,200 | 1,134 | 3,428 |
| `Boundary` | 111,715 | 343,858,924 | 129,245 | 11,945 | 29,025 |

The 1,824 referenced names of `Directs` form a subset of the 4,562
of `Targets`. Their original declaration positions and roles agree.
A name can belong to a different column in the larger question.
Of the 29,025 external names for `Boundary`, 443 were theorems
in the original solution. The 6,339,045 rows of this question use
13,276,012 table references. All three reconstructed streams matched
the lengths and SHA-256 digests of the inputs to native conversion. See `typed_questions` in
[the observations](OBSERVATIONS.json). The check of these data ends
at the input to conversion. Preserve and check the correspondence to
the module declarations separately.


A lookup needs its source table. For example, the theorem at source
line 1,000,252 has name 68,731 in the solution, 68,691 in B and
8,611 in `Boundary`. In all 111,715 cases those last two name
numbers differ. The projected names were matched through their
original components, source rows and producers. A comparison of
the new numbers would fail in every case. The four-column digest
in `identity_checks.statement_ranks` is computed separately for
each table.


#### What a producer must establish

Fix the source and freeze every view before asking the checker to
read it. Bind each native declaration to its original position,
structured name, ordered universe parameters, type and complete body.
Include every constructor and recursor, the primitive declarations,
the binder information and the computational content of opaque
constants. Read the resulting modules back and compare the data.
Authenticate all files, including `.olean.server` and
`.olean.private` when present. A digest identifies bytes relative
to a trusted record. The record itself needs an independent source
and the files must remain immutable for the duration of a run.

The following distinction is essential for the local checking rule.

* A **producer** supplies its genuine private declarations, including
  all proofs. A successful `--module` run checks those declarations in
  the environment loaded from the imports.
* A **statement view** preserves the public and server bytes and the
  original imports. It retains the full computational declarations.
  Earlier theorems can appear by statement in that view. Bind every
  such statement to a theorem at an earlier, checked producer. Use
  theorem type, ordered parameters and name in the same context.
* An **answer view** exposes the original proofs needed for one
  comparison. For the other theorems it supplies statements.
  In a comparison, check exactly which provider and declaration kind
  the checker reports for each name. The proof check of the full
  producer is a separate premise even when the answer includes the
  witness.

For example, the comparison of `Statement` with `Sol030` reported
**zero local declarations** in the question. It matched 40,151
declarations by name to the producer, including 31,417 theorem
statements. The proof-bearing run for `Sol030` had to check all
40,151 local declarations. Counting the first zero as proof of
those declarations would invalidate the argument.

The challenge comparison uses three related sets. `Surface` contains
the 27,234 declarations given to the local challenge check, including
14,167 theorem obligations. `Targets` and `Directs` respectively
enumerate the 3,858 requested signatures and the 516 direct holes.
The last two sets are included in the first. `Boundary` presents
the 111,715 theorem signatures required by B to the producers in A.
Require the same proof origins at the original positions when checking
the compact import with its computational dependencies. For this purpose `Signed` asks
the question as a single file and `Frontier` asks it in the module
system used by `Sol030`. Both cover 147,521 records. `Boundary` and
`Signed` use answer files with the selected proofs in the private
region. For `Frontier` make the same proof data visible at all three
region levels. Check the readback and match every selected proof to its
source. In all three comparisons, require **111,715 theorem answers and
zero axiom answers** for the selected statements. A chain ending at
another assumption leaves an obligation open. Account for the three
original axioms separately.

#### Reading the last line of a comparison

In this release, `check done` marks the end of local checking.
The [driver](https://github.com/leanprover/con-ron/blob/45af676e734c2abdf6d3178f86bdf945b701b963/crates/con-ron-core/src/driver/worker.rs#L356-L363)
then calls the reporting routine. It
[collects the complete list before printing it](https://github.com/leanprover/con-ron/blob/45af676e734c2abdf6d3178f86bdf945b701b963/crates/con-ron/src/std_io.rs#L269-L295).
For each reported declaration,
[the line formatter](https://github.com/leanprover/con-ron/blob/45af676e734c2abdf6d3178f86bdf945b701b963/crates/con-ron/src/modular.rs#L456-L491)
calls [an index builder](https://github.com/leanprover/con-ron/blob/45af676e734c2abdf6d3178f86bdf945b701b963/crates/con-ron-core/src/frontend/modular/worker.rs#L368-L380)
that visits the constants of the question module.

For `Statement` against `Sol001` the source-level loop count on that
path is `126680 × 130030 = 16472200400`. This count describes the
reporting code. It gives no elapsed time or machine instruction count.
Record the exit code **after the process finishes**, and check the whole
transcript. A line accepting zero local declarations can precede a large
comparison report.


#### What the time measurements cover

These GNU `time` measurements on a shared Linux host refer to
whole commands with one checker worker. The third column is the
last internal elapsed time on stderr. Subtracting it from wall time
gives only an estimate of the time remaining, including any stalls
and process exit. No CPU measurement isolates the reporting loop.

| Question and producer | Keyed rows × home constants | Internal seconds | Wall seconds | User CPU seconds | Peak KiB |
| --- | ---: | ---: | ---: | ---: | ---: |
| `Statement`, `Sol001` | 126,680 × 130,030 | 40.599 | 2,767.19 | 2,362.34 | 3,344,588 |
| `Statement`, `Sol043` | 47,597 × 49,170 | 82.050 | 498.94 | 363.74 | 7,514,612 |
| `Boundary`, `Sol029` | 111,715 × 111,715 | 93.098 | 3,030.81 | 2,162.03 | 11,959,112 |

In the first row the checker reported 40.598 seconds of parsing and
0.001 seconds of local checking. Roughly 2,726.59 seconds of wall time
remained. This is worth allowing for when setting a timeout.
[Only theorem values require a lookup in this index](https://github.com/leanprover/con-ron/blob/45af676e734c2abdf6d3178f86bdf945b701b963/crates/con-ron-core/src/frontend/modular/worker.rs#L917-L936).
For example, the 101,318 axiom questions answered by `Sol001`
theorems still trigger the construction of the index.

Two adjacent producer checks with two workers illustrate the
importance of the imported data. `Sol035` loaded seven modules
with their full files and peaked at 14,380,008 KiB (13.71 GiB).
`Sol036` loaded eight, using statement projections of `Sol030`
through `Sol035`, and peaked at 6,183,176 KiB (5.90 GiB). They
have different home declarations. There is no controlled estimate
of the savings from these two runs. For the individual measurements
see `native_timings` in [the observations](OBSERVATIONS.json).


The table `native_timings.complete_run` records all 126 native checks,
under the same labels as the saved reports. For the 59 `Statement`
reports, the sum of (keyed rows × home constants) is 108,356,242,729
iterations of the source loop above. To reproduce this number, use
the declaration **groups** for the first factor and the number of
**constants** for the second. `Core` has no such report.

For `Signed` the internal marker was at 110.267 seconds. The wall
time was recorded as 1 h 19 min 22 s, to whole seconds. A timeout
based on the marker alone would miss most of that process. The
measurements have no fixed relation to available memory or to
another host's elapsed time. The maximum resident size is per
process, and wall intervals of concurrent jobs overlap.

<details>
<summary>Checker commands for an authenticated set of views</summary>

Here is a directory convention for an independent replay. Each
directory below is a separate, read-only search path. Put the complete
local producer in `home/NAME` and the corresponding `Statement` plus
the full producer in `statement/NAME`. Earlier units supply the
authenticated import views described above. For the compact B chain
include `Core` and `Frontier`. Put the named questions and their answer
views in `query/QUESTION`. Use separate directories for the two
comparisons involving `Surface`. Provide the full import topology
for graph checks. Use `graph/combined` for the chain through `Sol029` and
`graph/dense` for the chain through `Frontier`. Choose the root of this
layout as `VIEWS`. Keep the manifest outside this directory. Use
a trusted list of all relative file paths, in byte order, with
GNU `sha256sum` hashes. If views share storage, make all targets
read-only and keep all path components fixed. Account for every
file reachable by the checker, including symbolic links. The
inventory walks the files again to catch accidental omissions and
extras. It cannot protect a directory writable by an adversary.

Use a new writable output directory outside this tree. The following
Bash commands stop on a decline, rejection or tool error. They also
save the outputs for the separate name, type and coverage audit.

```bash
(
  set -euo pipefail
  : "${VIEWS:?absolute path to the read-only view directories}"
  : "${MANIFEST:?absolute path to their authenticated manifest}"
  : "${OUT:?absolute path to the output directory from the build steps}"
  : "${CR:?absolute path to the pinned release checker}"
  results=$(mktemp -d "$OUT/native.XXXXXXXX")
  printf 'Checker transcripts in %s\n' "$results"
  inspect_inputs() (
    set -euo pipefail
    export LC_ALL=C
    cd "$VIEWS"
    test -z "$(find -L . ! -type d ! -type f -print -quit)"
    find -L . -type f -printf '%P\0' | sort -z |
      xargs -0 -r sha256sum -- > "$1"
    test -s "$1"
    cmp "$1" "$MANIFEST"
  )
  inspect_inputs "$results/before"

  check_view() {
    local relative=$1 label=$2 code
    shift 2
    test -d "$VIEWS/$relative"
    if "$CR" --verified --jobs=1 --search-path="$VIEWS/$relative" "$@" \
        >"$results/$label.out" 2>"$results/$label.err"
    then code=0
    else code=$?
    fi
    printf '%s\t%s\n' "$label" "$code" >>"$results/status.tsv"
    test "$code" -eq 0
  }

  check_view home/Core core --olean --module Core
  for ((i=1; i<=59; ++i))
  do
    printf -v unit 'Sol%03d' "$i"
    check_view "home/$unit" "$unit-body" --olean --module "$unit"
    check_view "statement/$unit" "$unit-link" \
      --olean --module --compare Statement "$unit"
  done

  check_view graph/combined graph --check-graph --compare Surface Sol059
  check_view graph/dense imports --check-graph --compare Sol059 Sol029
  check_view graph/combined schedule --olean --schedule-commands --compare Surface Sol059
  for name in Boundary Signed Frontier
  do
    check_view "query/$name" "$name" --olean --module --compare "$name" Sol029
  done
  check_view query/Challenge challenge --olean --module --compare Challenge Surface
  for name in Targets Directs Surface
  do
    check_view "query/$name" "$name" --olean --module --compare "$name" Sol059
  done
  inspect_inputs "$results/after"
  cmp "$results/before" "$results/after"
  cat "$results/status.tsv"
)
```

Graph and schedule reports describe topology and work assignments.
They carry no proof verdict. An independent `--modular` run can
also check an entire reachable graph when the full private files are available and memory permits.
Use a single fixed view for that command, with the complete private
proofs of *all* its producers.

```bash
: "${FULL_LIBRARY:?absolute path to a separate authenticated full library}"
"$CR" --verified --jobs=1 --search-path="$FULL_LIBRARY" \
  --olean --modular --compare Surface Sol059
```

These two procedures have distinct resource requirements. Report
precisely which was executed. Loading all private files for a
single graph can exceed the memory used by separate local runs.
Check the graph's import edges independently of its proof bodies.
Directory names in this example are a convention for setting up
a replay. The measured outputs and the limits of each claim are
recorded in [the accompanying observations](OBSERVATIONS.json).

</details>

For a composed verdict, start from `Core`, validate the producers in
A, discharge all the assumptions of `Frontier` against A and then
check the producers in B. Match each answer to its full producer.
Finally match the provided part of `Challenge` to the checked
solution and cover the rest by the local challenge check. Reject a
missing name, a duplicate, a different role, a change to an import
or a circular justification. A successful graph query alone concerns
the imports. A successful local comparison concerns its stated
environment. The argument for the whole library uses both, together
with the complete checked cover and the source-to-module mapping.


<details>
<summary>Audit all saved reports, request locations and statement providers</summary>

#### Check the saved transcripts

Set `RESULTS` to the directory printed above. The portable check below
compares the set of 129 labels, every exit value, the number of LF
records and a SHA-256 digest of the complete sorted standard output
for each invocation. It does not discard duplicate lines. Sorting
allows the checker to report items in a different order. For the
schedule only, retain the command role and the quoted module names
following ` -- `. The executable and search paths are local choices.
For this display check use paths without the literal sequence ` -- `.
Inspect the checker version, executable, flags, search paths and
authenticated inputs separately. Times and progress on standard error
are machine dependent.

```bash
(
  set -euo pipefail
  export LC_ALL=C
  : "${RESULTS:?directory printed by the preceding replay}"
  src="$ROOT/docs/OBSERVATIONS.json"
  tmp=$(mktemp -d "$OUT/reports.XXXXXXXX")
  jq -er '
    .native_replay.outputs as $r |
    if ($r | length) != 129 then error("incomplete replay") else
      $r | to_entries[] | [.key,.value.lines,.value.sorted_sha256] | @tsv
    end' "$src" > "$tmp/reference"
  test "$(wc -l < "$tmp/reference")" -eq 129
  awk -F '\t' '{print $1 "\t0"}' "$tmp/reference" | sort > "$tmp/want"
  sort "$RESULTS/status.tsv" > "$tmp/got"
  cmp "$tmp/want" "$tmp/got"
  report_text() {
    if test "$1" != schedule
    then
      cat "$RESULTS/$1.out"
    else
      awk -F ' -- ' '
        NF!=2 {exit 1}
        / --check-graph / {print "graph", $2; next}
        / --compare / {print "comparison", $2; next}
        {print "producer", $2}
      ' "$RESULTS/schedule.out"
    fi
  }
  while IFS=$'\t' read -r label n h
  do
    [[ "$label" =~ ^[A-Za-z0-9-]+$ && $h =~ ^[0-9a-f]{64}$ ]]
    test "$(wc -l < "$RESULTS/$label.out")" -eq "$n"
    got=$(report_text "$label" | sort --parallel=1 -S 32M -T "$tmp" | sha256sum)
    if test "${got%% *}" != "$h"
    then
      printf 'Transcript differs for %s\n' "$label" >&2
      exit 1
    fi
  done < "$tmp/reference"
  printf '%s\n' 'All status records and sorted report digests agree.'
)
```

A digest mismatch is a difference to investigate. The reference
records describe the pinned inputs, views and checker release.
A changed spelling of a module name can change the report. Even when
a report matches, an independent reader must verify how those modules
correspond to the original declarations. A matching outcome alone
does not authenticate that mapping.

#### Authenticate the native inputs

The observation record gives a way to distinguish different native
inputs even when their checker outputs happen to be identical. It
lists a reference digest per directory for the following **minimal**
arrangement. The file names in each directory are the module names
used for lookup. Keep all three regions of each module, except that
`Boundary`, `Signed`, `Challenge`, `Surface`, `Targets` and `Directs`
have just the public file.

* In `home/Core` keep `Core` alone. For any other `home` start
  with `Core`. For B add `Frontier`. Add the previous producers of
  the same segment, then the current producer in full. In the
  runs for `Sol001` through `Sol005` and `Sol030` through `Sol035`
  the previous producers were available in full. Elsewhere use the
  previous statement views.
* For every `statement` directory use the same structure with
  statement views of **all** earlier units of that segment,
  the full current producer and its statement view installed as
  `Statement`. `Sol030` in both local checks uses the compact import.
* The combined graph contains all producers plus `Surface`.
  The compact graph contains all producers plus `Frontier`. Use
  the corresponding form of `Sol030`. The graph inspection and
  the schedule for the combined graph share one directory.
* In `query/Challenge` keep `Core`, `Challenge` and `Surface`.
  For each other query keep `Core`, the query and its answer
  views under the original producer names. Use 29 answer views
  for `Boundary`, `Signed` and `Frontier`, and 59 for `Surface`,
  `Targets` and `Directs`. In the last three the full chain through
  `Sol029` identifies the source providers.

We computed the reference list from the individual file digests
recorded during construction and readback. The layout removes
unrelated files from the search paths. It counts every path,
including repeated uses of the same file. Each local digest is over
a byte-sorted GNU `sha256sum` manifest using the file name without
its directory. The combined digest uses paths relative to `VIEWS`.

Use the following optional comparison on a replay with these exact
bytes. Independently regenerated native files can have different
byte representations. In that case establish a new authenticated
manifest and check the correspondence of the declarations. Sharing
digests with an untrusted source cannot authenticate the source.

```bash
(
  set -euo pipefail
  export LC_ALL=C
  work=$(mktemp -d "$OUT/pins.XXXXXXXX")
  src="$ROOT/docs/OBSERVATIONS.json"
  cmp "$RESULTS/before" "$RESULTS/after"
  jq -er '.native_replay.views.directories | to_entries[] |
    [.key,.value.files,.value.sha256] | @tsv' "$src" > "$work/expected"
  test "$(wc -l < "$work/expected")" -eq 128
  while IFS=$'\t' read -r dir count pin
  do
    awk -v prefix="$dir/" '
      index($2,prefix)==1 {print $1 "  " substr($2,length(prefix)+1)}
    ' "$RESULTS/before" > "$work/single"
    test "$(wc -l < "$work/single")" -eq "$count"
    actual=$(sha256sum "$work/single")
    if test "${actual%% *}" != "$pin"
    then
      printf 'Different data in %s\n' "$dir" >&2
      exit 1
    fi
  done < "$work/expected"
  check_pin "$(jq -er '.native_replay.views.combined.sha256' "$src")" "$RESULTS/before"
)
```


#### Plan disk space before copying data

The reference layout uses **7,301 paths in 128 directories**. Copying
each occurrence into a separate file would give **598,766,244,600
bytes**. Counting each distinct SHA-256 digest once gives **399 file
contents and 74,137,789,864 bytes** (about 69.05 GiB). We checked
the lengths in a temporary layout of read-only links to the recorded
files. The largest directory for a local consumer was `query/Surface`
at 8,141,600,696 bytes. The larger diagnostic view `graph/dense`
accounts for 65,369,257,232 bytes on its own.

Use immutable shared files for repeated inputs. Keep each directory's
bindings fixed and check **every path and digest**. Sharing files
with the same basename is unsound. For example, the two `Sol030`
files bearing the same name may designate different imports.
A length check alone will also miss a substitution of equal size.

These numbers describe logical data lengths in the stated layout.
The reference hash command visits each path, so it processes the
larger logical total twice, once before and once after the checks.
The sizes exclude the archives, extracted NDJSON selections, logs, indexes,
filesystem overhead and any intermediate data generated during
translation. Allow for those files separately and measure resident
memory on the intended host. There is no need to store the 99,741,333,546 raw
solution bytes while preparing a selection.

After the manifest checks above, GNU find and GNU awk can reproduce
the counts using the files visible to the checker. The output fields
are the number of paths, bytes summed over paths, number of distinct
digests, and bytes summed over distinct digests.

```bash
(
  set -euo pipefail
  export LC_ALL=C
  work=$(mktemp -d "$OUT/sizes.XXXXXXXX")
  check_pin cbfdb1c5e2b7acca9cecf3a1147cf463094a87df9caa4a96200b02ce9be17528 \
    "$RESULTS/before" >/dev/null
  (cd "$VIEWS" && find -L . -type f -printf '%P\t%s\n') |
    sort > "$work/lengths"
  gawk -v sizes="$work/table" '
    function need(v) {if (!v) {bad=1; exit 1}}
    ARGIND==1 {
      need(NF==2 && !($1 in bytes) && $2>0)
      bytes[$1]=$2
      next
    }
    {
      need(NF==2 && ($2 in bytes) && !($2 in seen))
      seen[$2]=1
      n=bytes[$2]
      total+=n
      if ($1 in known) need(known[$1]==n)
      else {known[$1]=n; unique+=n}
      printf "%s\t%s\t%.0f\n",$2,$1,n > sizes
    }
    END {
      if (bad) exit 1
      need(length(seen)==length(bytes) && length(bytes)==7301)
      printf "%d %.0f %d %.0f\n",length(seen),total,length(known),unique
    }
  ' "$work/lengths" "$RESULTS/before"
  check_pin f670b9a8f3ee0f3102e47a9d789d4840528c9cf1d82b120f64a9960846295272 \
    "$work/table" >/dev/null
)
```


#### Match each request to its producer

The following check starts with the original comparator, the two
locator tables, the interval endpoints and the four type categories.
It assigns each solution row to a producer, cross-checks the source
declaration number, and reconstructs the exact theorem answers
expected from `Targets` and `Directs`. Run it after the transcript
check. Its use of two report headers and literal display names is
specific to this version and these requests.

The two physical regions contain 2,388 and 1,470 of the requests,
including 443 and 73 direct holes respectively. Twelve producers in
A and eleven in B supply the answers. These 23 producers and the 23
large cones in the size calculation are different sets. The first
29 requests occur in six producers. The 19 additional challenge
requests occur in eight. None of these counts is a count of
independent mathematical results.

In the locator masks the low 29 bits identify the primary cones.
They are zero exactly when the last eight hexadecimal digits have
an even leading digit and seven trailing zeroes. A one-based row
and a one-based declaration index select the same unit. The table
subtracts one from the declaration index for its explicitly
zero-based output column. The high-numbered requests give the
original order of the 29 main roots.

```bash
(
  set -euo pipefail
  export LC_ALL=C
  work=$(mktemp -d "$OUT/assignment.XXXXXXXX")
  src="$ROOT/docs/OBSERVATIONS.json"
  jq -er '.native_replay.unit_intervals[] |
    [.first,.last,.decl_first,.decl_last,.name] | @tsv' "$src" > "$work/units"
  jq -er '.theorem_names[]' "$COMPARATOR" > "$work/names"
  jq -er '.statement_shapes.by_ordinal | explode[] | .-48' "$src" > "$work/types"
  awk '$1>=35 && $1<=63 {print substr($3,2) "\t" $1-34}' \
    "$PKG/requests/challenge.ids" > "$work/ranks"
  paste "$work/names" "$work/types" \
    <(tail -n +2 "$PKG/receipts/challenge-locator.tsv") \
    <(tail -n +2 "$PKG/receipts/solution-locator.tsv") > "$work/rows"
  awk -F '\t' '
    BEGIN {
      OFS="\t"
      split("exact display annotation both",word," ")
      print "ordinal","name","headline_rank","outside_headline_cones", \
        "direct_hole","challenge_row","solution_row", \
        "solution_decl_zero_based","shard","producer","type_data_difference"
    }
    FILENAME==ARGV[1] {
      lo[FNR]=$1; hi[FNR]=$2; a[FNR]=$3; b[FNR]=$4; title[FNR]=$5
      n=FNR; next
    }
    FILENAME==ARGV[2] {rank[$1]=$2; next}
    {
      if (NF!=13 || $3!=FNR || $9!=FNR || $2!~/^[0-3]$/) exit 1
      j=1; while (j<=n && hi[j]<$11) j++
      if (j>n || $11<lo[j] || $10<a[j] || $10>b[j]) exit 1
      extra=($7 ~ /[02468aceACE]0000000$/)
      print FNR,$1,(FNR in rank ? rank[FNR] : "-"),extra,$8,$5,$11, \
        $10-1,(j<=30 ? "A" : "B"),title[j],word[$2+1]
    }
    END {if (n!=60 || FNR!=3858) exit 1}
  ' "$work/units" "$work/ranks" "$work/rows" > "$work/map.tsv"
  check_pin c43eb377b4cfe9e50daa841c53eaf3633743a6e799f9776748b0af7d614b8a90 "$work/map.tsv"
  {
    head -1 "$work/map.tsv"
    sed -n '2,30p' "$work/map.tsv" | sort -t $'\t' -k3,3n
  } > "$work/headlines.tsv"
  check_pin c548586a11dc84aa2e1965ce4b6dbce09ce2a5240306fa4a2998bcf7c50d09f9 "$work/headlines.tsv"
  for query in Targets Directs
  do
    awk -F '\t' -v q="$query" -v quote="'" '
      FNR>1 && (q=="Targets" || $5==1) {
        print "con-ron: hole " $2 " (axiom) justified by " $10 quote "s theorem"
      }' "$work/map.tsv" | sort > "$work/$query.expected"
    tail -n +3 "$RESULTS/$query.out" | sort > "$work/$query.actual"
    cmp "$work/$query.expected" "$work/$query.actual"
  done
  printf '%s\n' "$work/map.tsv" "$work/headlines.tsv"
)
```

Read the two tables in comparator order and in main-root order,
respectively. Sorting the displayed answer lines preserves
multiplicity. Replacing a missing theorem with a duplicate leaves
the row count unchanged but changes the comparison.


#### Match the answers to the checked producers

A second check uses complete output lines. Number the bits from zero
in this order, `Boundary`, `Signed`, `Frontier`, `Surface`,
`Targets`, `Directs`. For each distinct answer retain the six-bit
mask of the questions in which it occurs. For example, mask 63
selects a direct hole whose theorem was also used to justify an import
of B. There are 337 such names. A replacement with a different
theorem of the same type would change the name in this comparison.

The expected multiplicities were computed from original declaration
positions and the question selections before joining the checker
outputs. The six questions require 438,365 answers with multiplicity.
There are 152,302 distinct lines. The two sides share 22,453,
comprising 12,442 theorems, 9,022 definitions, 941 inductive groups
and 48 opaque constants. The following GNU awk check requires an
exact match to a unique producer for each line. It uses the reports
already checked above, including the two header lines per file.
It checks the nine nonempty masks overall and the 159 nonempty
combinations of mask and producer. It also checks the position of
every mask and role. A count-preserving substitution could otherwise
pass. Each declaration in the original solution contributes one mask
byte. The first 11,357 masks are zero for `Core`. Beyond `Core`, each
report line contributes one role byte as well, `T`, `D`, `I` or `O`.
The script keeps the byte order of the supplied checker release.

```bash
(
  set -euo pipefail
  export LC_ALL=C
  work=$(mktemp -d "$OUT/answers.XXXXXXXX")
  jq -er '.native_replay.answers.membership | to_entries[] |
           [.key,.value] | @tsv' "$ROOT/docs/OBSERVATIONS.json" |
    sort -n > "$work/expected"
  jq -er '
    .identity_checks.membership_by_producer.expected_from_original_ids |
    to_entries[] | .key as $owner | .value | to_entries[] |
    [$owner,.key,.value] | @tsv
  ' "$ROOT/docs/OBSERVATIONS.json" | sort > "$work/expected.by-owner"
  cd "$RESULTS"
  questions=(Boundary.out Signed.out Frontier.out Surface.out Targets.out Directs.out)
  links=()
  for ((j=1; j<=59; ++j))
  do
    printf -v label 'Sol%03d-link.out' "$j"
    links+=("$label")
  done
  gawk -v table="$work/local" -v order="$work/mask" -v roles="$work/role" '
    BEGIN {
      role["theorem"]="T"; role["inductive type"]="I"
      role["definition"]="D"; role["opaque constant"]="O"
      for (i=1; i<=11357; ++i) printf "%c",0 > order
    }
    function need(v) {if (!v) {bad=1; exit 1}}
    FNR<=2 {next}
    ARGIND<=6 {
      bit=lshift(1,ARGIND-1)
      need(!and(mask[$0],bit))
      mask[$0]=or(mask[$0],bit)
      next
    }
    {
      need(match($0,/ (Sol[0-9]{3})\x27s (theorem|inductive type|definition|opaque constant)$/,a))
      need(FILENAME==a[1] "-link.out")
      printf "%s",role[a[2]] > roles
      printf "%c",($0 in mask ? mask[$0] : 0) > order
    }
    $0 in mask {
      need(!($0 in found))
      found[$0]=1
      tally[a[1] "\t" mask[$0]]++
    }
    END {
      if (bad) exit 1
      need(ARGIND==65 && length(mask)==length(found) && length(mask)>0)
      for (s in mask) count[mask[s]]++
      for (cell in tally) print cell "\t" tally[cell] > table
      for (m in count) print m "\t" count[m]
    }
  ' "${questions[@]}" "${links[@]}" | sort -n > "$work/measured"
  cmp "$work/expected" "$work/measured"
  sort "$work/local" > "$work/measured.by-owner"
  cmp "$work/expected.by-owner" "$work/measured.by-owner"
  src="$ROOT/docs/OBSERVATIONS.json"
  check_pin "$(jq -er '.native_replay.answers.source_flags_sha256' "$src")" \
    "$work/mask" >/dev/null
  check_pin "$(jq -er '.identity_checks.producer_order.all_beyond_core.role_order_sha256' "$src")" \
    "$work/role" >/dev/null
  cat "$work/measured"
)
```

The comparison links the displayed answers to producers. The
identity of the declarations also depends on the structured names,
their definitions and their types. In particular, a repeated display
string or a truncated name is inadequate evidence for a name match.


#### Compare order within and across the two sources

Here is a short check on the six reports alone. Run it on the pinned,
LF-terminated outputs after validating their headers and digests.
Each line printed below gives two filenames, the size of their
intersection, and the number of equal positions **after restricting
each list to the intersection**. A complete answer line includes
the name, role and producer.

The two dense interfaces preserve exactly the same order. Their
theorem subsequence is the `Boundary` report. In the challenge,
`Directs` is a subsequence of `Targets`, which is a subsequence of
`Surface`. Across the two different exports, the
22,453 lines shared by `Signed` and `Surface` coincide in only
4,655 positions. Matching by row number would misidentify most of
these declarations.

```bash
(
  set -euo pipefail
  export LC_ALL=C
  cd "$RESULTS"
  compare_answers() {
    gawk -v left="$3" -v right="$4" -v overlap="$5" -v same="$6" '
      function require(ok) {if (!ok) {bad=1; exit 1}}
      FNR<=2 {next}
      ARGIND==1 {require(!($0 in first)); first[$0]=++a; line[a]=$0; next}
      {require(!($0 in second)); second[$0]=++b
       if ($0 in first) order[++c]=$0}
      END {
        if (bad) exit 1
        require(a==left && b==right && c==overlap)
        for (i=1; i<=a; ++i)
          if (line[i] in second && line[i]==order[++j]) ++matches
        require(j==c && matches==same)
        print ARGV[1], ARGV[2], c, matches
      }' "$1.out" "$2.out"
  }
  compare_answers Signed Frontier 147521 147521 147521 147521
  compare_answers Signed Boundary 147521 111715 111715 111715
  compare_answers Surface Targets 27234 3858 3858 3858
  compare_answers Targets Directs 3858 516 516 516
  compare_answers Signed Surface 147521 27234 22453 4655
  compare_answers Boundary Directs 111715 516 337 23
)
```

</details>

## Parallel work on cores and hosts

An NDJSON parser reads one ordered stream in one process. In this
[revision of the driver](https://github.com/leanprover/con-ron/blob/45af676e734c2abdf6d3178f86bdf945b701b963/crates/con-ron-core/src/driver/check_main.rs#L445-L524)
`parse_source` and index preparation precede
[the worker phase](https://github.com/leanprover/con-ron/blob/45af676e734c2abdf6d3178f86bdf945b701b963/crates/con-ron-core/src/driver/check_main.rs#L308-L337).
A higher `--jobs` setting cannot enlarge the handle space. Separate
processes can parse **different, complete selections** simultaneously,
with separate stores and independent memory limits. The same partition
can be assigned to different machines.

For ordinary NDJSON, hand a worker the two archive hashes, the plans,
the selected lanes and their cut policies, the request and compiler
versions, and both expected output hashes. For the two supplementary
selections run `replay_pair` separately with lane 29 and lane 30. Give
each worker its own working directory. Reuse an authenticated copy of
the plans. Do not mix the level-numbering conventions. Return the two
input digests, checker digest, command line, exit status, complete
checker output and the exact justification names. Match those names
to the challenge ledger. A missing result leaves the assignment open.

The 199 compressed frames in our local solution archive are **storage
boundaries**. A reader with an authenticated index can distribute I/O
and decompression. No frame by itself need be a dependency cone. The
portable C99 and Rust commands here read the complete decoded stream in
order and verify its digest. They need no frame index. Indexed replay
which skips bytes must bind the index and skipped extents independently.
The number of frames does not imply a number of independent proofs.

For modules, use the same immutable parts at every worker. Check the
graph at the coordinator and assign each reachable solution module to a
worker. A worker checks its module in its declared context. The following
example uses an inventory of five module names from the million-line
trial. It illustrates the distribution step for readers who have prepared
these module parts. They are data derived from the source export and are
outside this package. Set `REPLICA_A` and `REPLICA_B` to absolute paths
with the same authenticated module inventory, and `MANIFEST` to an
absolute path listing relative names and their SHA-256 values. A fresh
log directory ensures no result from an earlier run can fill a gap.

```bash
LOG=$(mktemp -d)
(
  cd "$REPLICA_A"
  sha256sum -c "$MANIFEST" > "$LOG/check-graph.before"
  "$CR" --verified --jobs=1 --search-path="$REPLICA_A" --check-graph RealEnd
  "$CR" --verified --jobs=1 --search-path="$REPLICA_A" --check-graph \
    --compare FirstClaim RealEnd
)
check_queue() (
  set -euo pipefail
  local replica=$1 label=$2
  shift 2
  cd "$replica"
  sha256sum -c "$MANIFEST" > "$LOG/$label.before"
  local unit
  for unit in "$@"
  do
    "$CR" --verified --jobs=1 --search-path="$replica" --olean --module "$unit" \
      > "$LOG/$unit.log" 2> "$LOG/$unit.err"
    printf '%s\n' "$unit" >> "$LOG/$label.complete"
  done
  sha256sum -c "$MANIFEST" > "$LOG/$label.after"
)
check_queue "$REPLICA_A" first RealOne RealThree RealEnd & first=$!
check_queue "$REPLICA_B" second RealTwo RealFour & second=$!
rc_a=0
rc_b=0
wait "$first" || rc_a=$?
wait "$second" || rc_b=$?
test "$rc_a" = 0 && test "$rc_b" = 0 || exit 1
LC_ALL=C sort "$LOG/first.complete" "$LOG/second.complete" > "$LOG/seen"
printf '%s\n' RealOne RealTwo RealThree RealFour RealEnd | LC_ALL=C sort > "$LOG/expected"
cmp "$LOG/expected" "$LOG/seen"
```

Match the inventory to the independently enumerated import closure.
Alongside those worker receipts retain a full modular check and the
modular comparison from the preceding section. Treat a missing module,
a changed digest, a duplicate substituting for a missing result, a
decline or a worker failure as an incomplete check. On multiple hosts
perform each queue locally and copy only its authenticated results to
the coordinator. A replication test on one machine cannot measure the
speedup of a cluster.

A local experiment ran these two queues on **two separate copies** of
one immutable set of files. The 18 parts for the solution and the small
synthetic comparison had identical hashes before and after the checks.
The two acyclic graphs contained five and six modules. The workers
reported 3,470, 2,794, 2,622, 2,471 and 0 accepted declarations for the
five solution modules, **11,357 in all**. Summing across home modules
counts each original declaration once. The second queue and first queue
had overlapping process intervals for 2.741 seconds in a 4.326-second
window. The interval includes wrapper overhead. The comparison log
matched the separate control byte for byte. This measures concurrency
on one machine. It gives no multi-host speedup estimate.

Nine additional controls exercised the result collector. A different
completion order passed. Missing, duplicate or extra work, a changed
manifest and worker exits 1, 2 and 3 all prevented success. The
collector controls used simulated status values. The actual module
verdicts are recorded independently.

Allocate workers by the measured peak memory of their **concurrent**
input, index and checker processes, allowing headroom for the operating
system, buffers and other jobs. On an eight-core host, two single-worker
checks can run beside a three-worker check only if those peaks fit.
Overlapping cones may repeat substantial parsing and checking work.
Measure wall time, resident memory and any I/O bottleneck before scaling.

## Evaluating the evidence

Read a successful solution check and a successful comparison as two
different claims. A series of comparisons also needs a common source,
agreement on shared declarations, an acyclic justification of imported
proofs and a checked cover. For modular input, `--module` checks only the
module's own declarations in its loaded context. A successful isolated
challenge check can therefore coexist with a bad proof in an import.
Check the entire solution closure separately, including every producer.
Keep the import graph, data conversion and original signatures auditable.
Never replace a failed solution check with a successful isolated check
of its consumer.

The two checks concern Lean statements and their formal
dependencies. Identifying those statements with the intended mathematics
requires reading the definitions and hypotheses of the challenge. This
remains a separate question.

## Source and reuse

The slicing proof, scalar implementations, hosts, request indices and
this guide are distributed under the MIT license. The input archives,
third-party checkers and their repositories retain their respective
terms. No copy of the GLN proof library is needed in this package.
