# Certificates for powered descent

A fixed trajectory and a lower bound can be checked together. For a
32-step model of powered descent, the [integer checker theorem](proof/GFoldLosslessSOCP.lean#L2732)
gives both feasibility and a bound on the gap. A [stronger check](proof/GFoldLosslessSOCP.lean#L5004)
also covers the time between grid points. The model assumes constant
gravity and exact inputs. The examples are synthetic and provide no flight
certification or assurance of safe operation on a vehicle.

## The optimization problem

The [general model](proof/GFoldLosslessSOCP.lean#L805) uses an ordered field
with an [integer embedding](proof/GFoldLosslessSOCP.lean#L39). At each step
the specific thrust $u$ and slack $\sigma$ satisfy the Lorentz cone
conditions $\sigma\ge 0$ and $u\cdot u\le \sigma^2$. The
[update](proof/GFoldLosslessSOCP.lean#L532) holds the control constant on
each interval. The terminal position and velocity must vanish, and the
terminal log mass must meet a reserve constraint.

The discrete objective $J$ is the **sum of the slacks**.
Given a feasible trajectory and a dual feasible certificate, the
[duality theorem](proof/GFoldLosslessSOCP.lean#L919) bounds every feasible
objective from below by the same dual value $L$. It expresses $J-L$ as
the sum of stage terms and a weighted terminal reserve slack. An upper
bound on this sum is the gap budget supplied to the theorem.

[Exactness at one stage](proof/GFoldLosslessSOCP.lean#L399) requires
both cone constraints, a dual vector $w$ with $w\cdot w>0$ and
complementarity $w\cdot u=\mu\sigma$. Under these hypotheses the thrust
cone is tight. If $0\le a\le\sigma\le b$, then $a^2\le u\cdot u\le b^2$.
A small positive gap alone cannot imply equality.
[One explicit trajectory](proof/GFoldLosslessSOCP.lean#L2997) attains
the minimum of the discrete objective with a tight cone at every step.

## From integer packets to propellant

The [packet model](proof/GFoldLosslessSOCP.lean#L1967) uses 32 intervals
of $5/4$ seconds each. With $S=10^6$, divide the stored positions by
$32S$, velocities by $4S$, specific thrusts by $S$ and log masses by
$2400S$. For an accepted packet, the
[relative gap test](proof/GFoldLosslessSOCP.lean#L2648) gives

$$
0<L\le J,\qquad 10000(J-L)<L.
$$

Here the denominator is the positive lower bound. The basic check treats
physical thrust at each left endpoint. The [interval theorem](proof/GFoldLosslessSOCP.lean#L4977)
additionally bounds altitude, the glide cone, reserve and force throughout
each closed interval. The force bound applies to each mass ratio satisfying
[the exponential limit relation](proof/GFoldLosslessSOCP.lean#L1770).

A [separate propellant theorem](proof/GFoldLosslessSOCP.lean#L6214) assumes
[a supremum for every sequence bounded above](proof/GFoldLosslessSOCP.lean#L1793).
This supplies the mass ratios and the actual norm of specific thrust. For any positive initial mass
$m$, it gives the same relative gap inequality for the mass spent
$m(1-v_{\ast})$ and its lower bound $m(1-u_{\ast})$, where $u_{\ast},v_{\ast}$ are mass ratios.
The [competitors](proof/GFoldLosslessSOCP.lean#L6163) must satisfy the
specified velocity endpoints, dynamics, cone and reserve constraints.
The comparison uses each competitor’s corresponding exponential mass ratio.
The [affine certificate](proof/GFoldLosslessSOCP.lean#L9671) additionally
requires matching position and velocity endpoints and the specified
kinematics of competing trajectories.

## Arithmetic and implementation

[Word-level equivalence](proof/GFoldLosslessSOCP.lean#L13783) relates a
Lean checker on machine words to the integer interval test for every
source record. [Affine voting](proof/GFoldLosslessSOCP.lean#L14128)
requires a trusted 120-byte prefix and a decision other than the rejection
code. It identifies two agreeing records, checks the encoded problem and
gives the affine guarantees for the selected record.

The [C99 gate](c99/gfold_flight_gate.c) checks one supplied packet.
A rejected packet by itself says nothing about the feasibility of other
trajectories. The [inequality checker](c99/gfold_abort_gate.c) separately
checks a strict violation of a necessary condition.

The Lean proofs and the handwritten C programs have different scopes.
The Lean theorems do not verify the C implementations, JSON reader,
compiler or executable. The C tests replay fixed inputs. They do not
reproduce or test the process that originally produced those inputs.

## Read the fixed examples

The [reader](c99/check_examples.c) checks 24 records in 11 JSON files.
It expects the published field order, case names, scales, integer syntax
and array lengths. Each record contains the initial data and a packet
with a direction, 32 controls and 32 slacks.

* Ten base packets pass both the discrete and whole-interval checks.
  The `gate` field records the discrete result.
* Twelve packets additionally supply two direction endpoints. All pass
  the affine whole-interval check. For ten of these, the constant direction
  misses the strict gap threshold (code 23). For the other two, both
  directions pass. The fields `constant_gate` and `affine_gate` give the
  whole-interval results.
* The [burn](examples/cases.json) and [tilt](examples/gust.json) reports
  each contain a reason, witness and bound. Their zero packets are
  placeholders. Code 11 rejects the zero slack. The separate inequality
  check establishes the reported violation.

For every accepted packet the reader sums the slacks, evaluates the
directional bound and checks the gap. It compares the affine sum with
an independent expression using the position and velocity endpoints.
The [reference calculation](c99/test_gfold_reference.c) uses decimal
limbs and direct sums over earlier controls. It checks all 33 nodes
and all 32 intervals of each accepted packet, including the polynomial
force bounds at both ends of each interval. For the two placeholders it
checks the failure at the first slack. In all 24 cases the reader also
checks a pair of identical byte records and a one-bit disagreement.

## Reproduce the checks

From the repository root, follow the
[Lean setup](../../README.md#reproduce-the-lean-checks) and run

```sh
./scripts/recheck.sh --strict-lexical --elegance certificates/rocket-landing
```

The [source record](receipts/originals.json) identifies the Lean 4.36.0
module. The recorded axiom audit found no dependencies on axioms among 2,742
module constants, including generated declarations. `leanchecker` accepted
the module. The 155 selected entry points guide readers through the proof.
The separate `nanoda_bin` check covered 3,172 declarations
in the dependency closure of all 1,567 public theorems.

The [C tests](../../scripts/test_rocket.sh) run on Linux with an ELF
target, Bash, GCC, GNU binutils, coreutils, sed, grep, AddressSanitizer
and UndefinedBehaviorSanitizer.

```sh
./scripts/test_rocket.sh
```

The script checks file digests, builds the four freestanding C units
and checks the ordinary linked object for unresolved symbols. It
compares test outputs from optimized and instrumented builds.
The tests cover all 25 flight status codes, the strict gap boundary,
byte encodings, voting and [between-node failures](c99/test_gfold_boundaries.c).
They also require rejection of 1,408 one-unit changes to individual
slacks and 31 changes to copies of the input files.

These results apply to the tested builds and inputs. They give no
worst-case execution time or guarantee of behavior on other processors.

[MIT license](../../LICENSES/MIT.txt)
