# Checking large integer certificates in Lean 4.36.0 and nanoda

A certificate with 438,272 cells of 128 bits has room for 56,098,816
bits per packed input. At that scale the direction in which a checker
reads the digits can dominate the time for the multiplication itself.
We encountered three separate costs while replaying a convolution
identity. The measurements below are from that development experiment.
The smaller examples in this release have different sizes and timings.

**Environment.** x86-64 Linux, Lean 4.36.0, single-threaded elaboration,
lean4export 3.1.0 and `nanoda_bin` 0.4.17. The
[Lean build pins the Rust checker](https://github.com/leanprover/lean4/blob/v4.36.0/src/CMakeLists.txt#L1071-L1083).
The times are observations from individual runs, with no adjustment for
machine load. They describe reduction workloads, not throughput of compiled
Lean programs.

## 1. Assemble a large product from its digits

In this version of nanoda,
[`nat_shr`](https://github.com/ammkrn/nanoda_lib/blob/4c544ed4099c8227f07d5de77ad1e69fb0740a27/src/util.rs#L160-L166)
forms a power of two and performs a big-integer division.
Right shifts on large operands became disproportionately expensive
when both the dividend and the divisor were long.

| Operation in the checker | Approximate elapsed time |
| --- | ---: |
| Shift a 14 MB value right by 1,048,576 bits | 39 s |
| Left shift in the comparison run | 0.07 s |
| Addition and comparison | 0.13 s |
| Multiply two 7 MB values | 1.47 s |

The first certificate computed a product and repeatedly extracted digits
from the top-level value. It elaborated in Lean. External checking hit
our 300 s timeout. A timeout gives no verdict on the statement.

We reversed the construction. The certificate supplies small leaves of
consecutive digits. Check each local condition on its leaf and assemble
the claimed product using left shifts and addition. For a low child
$(u,w)$ and high child $(v,z)$, where the second component gives the
**allocated** width in bits, use

$$
\operatorname{join}((u,w),(v,z))=(u+2^w v,\ w+z).
$$

Require $0\le u<2^w$ and $0\le v<2^z$. Keep the allocated widths even
when a high digit is zero. At the root, compare the assembled integer
with the product once. Proving digit-level claims also requires the
packing bounds that prevent carries across positions and a proof that
the supplied tree covers the required indices. A whole-integer equality
alone cannot replace those obligations.

The width of a leaf is a real trade-off. In a parameter sweep, 32, 128
and 256 cells per leaf took about 85.5, 151 and 209 seconds in nanoda.
Smaller leaves reduced the cost of local right shifts. Larger leaves
reduced the number of nodes. The roughly quadratic cost observed for
some division workloads is not a complexity guarantee for every shift.

## 2. Bound recursion depth separately from total work

A linear list of several thousand leaves reached `(kernel) deep recursion
detected`. We switched to a balanced binary tree (`LeafTree`), visiting
children recursively and joining them at the parent. For $L$ leaves the
tree height is $O(\log L)$ and it has $L-1$ internal nodes. The data still
have to be read. Increasing elaboration heartbeats would not address the
depth of this traversal.

With 128 cells per leaf we used 3,424 leaves for each input and 6,848 for
the product. The proof checked leaf counts, local bounds, the global
multiplication and selected digits. It used bounded shifts within leaves.

## 3. Distinguish the low words of numeral literals

Many distinct large naturals in our input started with the same low
digits. Checking slowed down sharply. Changing just the low word
identified a second effect, independent of tree depth.

| Leaves | Same low 64 bits | Distinct low words |
| ---: | ---: | ---: |
| 128 | 5.5 s | 0.05 s |
| 256 | 22.5 s | 0.10 s |

Keeping only the low 32 bits equal did not reproduce the slowdown.
Doubling the number of leaves multiplied these two timings by about
four and two respectively. This is consistent with quadratic and linear
scaling over those two points. It does not by itself establish an
asymptotic bound or identify a particular cache.

The following source path explains why 64 bits matter.

1. [`Hashable Nat`](https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Data/Hashable.lean#L15-L16)
   converts the value to `UInt64`.
2. [`Literal.hash`](https://github.com/leanprover/lean4/blob/v4.36.0/src/Lean/Expr.lean#L25-L29)
   delegates natural literals to that instance. The
   [`Expr.lit` case](https://github.com/leanprover/lean4/blob/v4.36.0/src/Lean/Expr.lean#L513)
   mixes the result with a fixed constructor tag.
3. [The C++ expression data constructor](https://github.com/leanprover/lean4/blob/v4.36.0/src/kernel/expr.cpp#L96-L105)
   stores 32 bits of the mixed result. Two values differing only above
   bit 63 already have identical input to the mix. This observation
   concerns the `Expr` path. The separate `mpz::hash()` helper alone would
   not explain the 32-bit control.

A small diagnostic isolates the expression hash. Save this as
`LiteralHash.lean` outside the proof collection and run it with
`lean -j1 LiteralHash.lean` using Lean 4.36.0.

```lean
import Lean

open Lean in
#eval show IO Unit from do
  for x in [7, 7 + 2^32, 7 + 2^64] do
    let e := Expr.lit (.natVal x)
    IO.println (x, hash x, hash e)
```

Each line shows the number, then the natural-number hash and the
expression hash. The first and last expressions have the same hash.
Changing bit 32 changes the result in this example.

```text
(7, (7, 2256147412))
(4294967303, (4294967303, 819958325))
(18446744073709551623, (7, 2256147412))
```

For leaf number $i<2^{64}$ and payload $p_i$, store
$2^{64}p_i+i$. Recover the payload with a single right shift by 64 **on
that leaf** before doing any arithmetic. Then
$\lfloor(2^{64}p_i+i)/2^{64}\rfloor=p_i$. Tags are discarded, so changing
one cannot affect the numerical certificate. Distinct tags remove the
systematic equality of the inputs to the mix. Collisions in the stored
32-bit field remain possible.

## End-to-end observation

Before tagging, one long run of the complement check was stopped after
400 seconds. For the balanced, tagged certificate with 128-cell leaves,
a later run spent 97.47 s compiling the source, 31.59 s in `leanchecker`
and 171.24 s in nanoda. These are separate stages. The parameter sweep
above used different runs.

When diagnosing a similar slowdown, hold the payloads and local predicate
fixed. Vary only the placement of shifts, tree shape, or numeral encoding
in each comparison. Record the command, tool versions, leaf count, width
and time for each checker. In particular, check the exported term as well
as elaboration time. The two kernels can have quite different cost profiles.
