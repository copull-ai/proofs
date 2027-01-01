# The inverse map in a configuration degeneration

Natsuki Yamaguchi · [Copull](https://copull.ai) · [Proofs](https://github.com/copull-ai/proofs)

At the size proposed in S43146, a clean unitary first map needs
**more than $945P/256$ gates of type $T$ or $T^*$.** This allows
arbitrarily many Clifford gates and clean extra qubits, as well as
the outside unitaries specified in [the proof](argument.md).
The underlying bound controls every accumulation point of the
normalized inverse, including singular matrices. No bound on the
other two maps is required.

The result is a necessary condition. It leaves S43146 open for
general complex maps. A block implementation of very small success
probability may evade the gate constraint. The ledger reference is
S48403.

## What is formalized

Write $m=|G|/2^{2P+Q}$ here for the relative size called $\mu$ in
the proof. Put $w=4-2\sqrt2$. If the postselection succeeds with
probability at least $2^{-s}$ on every unit input, the trace and
size bounds imply
$$
      1\le 2^s w^t m,\qquad 2^{27P}m^{32}\le1.
$$
The [Lean source](proof/InverseCost.lean) starts at these two
inequalities. The arguments about tensors, projectors, Clifford
circuits and limits are in the mathematical proof. The code works
over nonnegative quantities satisfying the explicit order and
arithmetic laws in `Budget.Weights`. It takes $r^2=2$ and $w+2r=4$
as the defining equations of the two constants.

* `Budget.first` clears the square root using $7071^2<2\cdot5000^2$.
  `Budget.price` proves $10000w^{35}\le2557201$. Each intermediate
  upper bound is an integer comparison.
* `Budget.volume` eliminates the relative size. Raising to power 35
  gives $2^{945P}\le 2^{1120s}(w^{35})^{32t}$. If $32s<27P$,
  at least one paid gate is necessary. `Budget.tariff` then proves
  the strict bound $945P<1120s+256t$ by cancellation.
* `Budget.exactPrice` and `Budget.boundary` prove the decision rule
  in both directions and reject equality. `Budget.certificate`
  carries the inequality through an arbitrary prefix and continuation.
  `Budget.exclude` rules out the stated inputs on a failing stream.
  `Budget.clean` reads back the clean bound at $s=0$.

## Exact streaming decision

Supply equally padded binary expansions of $P,s,t$ from the most
significant bit, one digit of each per step. A zero word encodes
zero and any other word encodes one. Start the state at 945.
For digits $p,b,c$, set $k=945(1-p)+1120b+256c$ and use
$$
        z' = \min(2321,\max(0,2z-k)).
$$
The subtraction occurs only after checking its sign. An initial
word at or above 2321 always advances to 2321. The final state is
below 945 exactly when the strict inequality holds. For example
the strings for $(P,s,t)=(1,0,4)$ give $945,689,433,866$, while
$(1,0,3)$ gives $945,689,1122$. Equality at $(256,0,945)$ fails.

The unclipped state minus 945 is $945P-1120s-256t$ on the prefix
already read. At the lower endpoint no continuation can bring it
back above that endpoint. The same holds with the inequalities
reversed at the upper endpoint. Thus clipping preserves the query
even for integers too large to store in a word. The source also
proves an exact reading rule for every initial word and every
history, including the empty history. An interior output with known
$k$ determines the previous value as $(z'+k)/2$. At saturation it
determines an interval.

The exported function `l_Budget_step` has four unsigned 64-bit inputs
and a 64-bit result. The guarded sums need at most 13 bits, the
carried state 12 and the final decision one. The [state count
proof](storage.md) distinguishes reading in either direction and
summarizing intervals for parallel composition.

## Reproduction and scope

With a C99 compiler, Make and a symbol inspector, run

```sh
make integrity
make check
```

The [integer checker](c99/inverse_cost_cert.c) enumerates all 35
two-dimensional subspaces of $\mathbb F_2^4$ and all 200787
four-dimensional subspaces of $\mathbb F_2^8$. On each, the parity
of the number of nonsingular projections onto paired coordinates
equals the determinant of the restricted commutation form. It also
checks 8192 larger examples.

Using exact Gaussian integer ratios, the same checker generates all
24 one-qubit and 11520 two-qubit Cliffords modulo global phase.
For the latter it classifies the zero blocks by rank and checks the
actual scale against the unit coefficient bound. It checks all seven
rounded multiplications, each with a positive margin, and exercises
5392000 digit steps in the linked version. Independent full-width
comparisons use two 32-bit parts per input. These finite checks
complement the all-dimensions proof.

The [scalar function](c99/inverse_cost_scalar.c) is byte-identical
to the 2044-byte function emitted by Lean 4.36.0. The surrounding
file supplies the three unsigned primitives and locally suppresses
the unused entry-label warning. The two freestanding objects have
zero undefined symbols. The x86-64 object was executed. The
AArch64 object was cross-compiled and inspected only. See the
[object hashes and local CPU timing](receipts/scalar.json). Timing
covers a uniform traversal of the 2322 states and eight digit triples
and is separate from the information bounds.

The [verification record](receipts/verify.txt) includes a fresh check
of the initial environment and the file. The axiom ledger is empty
for all 111 module constants, including generated declarations.
The external kernel checked 552 declarations in the public theorem
dependency closure. The [scope record](proof/scope.json) gives
compiled dependency paths from all three concluding theorems.
