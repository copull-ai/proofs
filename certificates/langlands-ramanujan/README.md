# Square levels, integral lattices and character streams

A single matrix cell illustrates the distinction between the two levels.
If $c=N^2q$, conjugating by $\mathrm{diag}(N,1)$ sends
$(a,b;c,d)$ to $(a,Nb;c/N,d)=(a,Nb;Nq,d)$.
The two off-diagonal entries now vanish modulo $N$.
This is the setting for projection to a diagonal character.
On the larger group defined only by $c\equiv0\bmod N$, translation
by one already [defeats the proposed kernel identification](proof/LanglandsRamanujanShtukaBridge.lean#L972).

## The mathematical statements

* [Square-level spectrum](proof/LanglandsRamanujanShtukaBridge.lean#L1170).
  At a fixed eigenvalue, existence of a nonzero principal-level
  eigenfunction is equivalent to existence of a nonzero transformed
  character component. The theorem takes the unit coordinates, calculus,
  a divisibility law and inverse scaling on the good functions as inputs.
  [Transfer of a bound](proof/LanglandsRamanujanShtukaBridge.lean#L1142)
  also needs the [rational comparison](proof/LanglandsRamanujanShtukaBridge.lean#L1127).
  In particular its `real` field supplies the spectral alternative.
  The proof rules out the higher-weight branch at weight zero.
* [A five-cycle](proof/LanglandsRamanujanShtukaBridge.lean#L1551).
  The comparison map has determinant five. In characteristic zero,
  [transport of the operators](proof/LanglandsRamanujanShtukaBridge.lean#L2063)
  preserves their generated algebra and the traces of expressions in the
  specified model. When five is a nonunit, the norm obstructs an
  [additive bijection intertwining the two actions](proof/LanglandsRamanujanShtukaBridge.lean#L1946).
  The model separates rational information from the choice of lattice.
* [Trace reconstruction](proof/LanglandsRamanujanShtukaBridge.lean#L2737).
  Continuity extends trace agreement on a dense subset, and a simultaneous
  frame separates the multiplicities. [Descent](proof/LanglandsRamanujanShtukaBridge.lean#L3019)
  takes the property on the integral side and its behavior under
  untwisting as hypotheses. The [simultaneous twist construction](proof/LanglandsRamanujanShtukaBridge.lean#L3571)
  describes an obstruction to inferring continuity from local tests
  under the stated tower and positive-rank hypotheses.

The [source](proof/LanglandsRamanujanShtukaBridge.lean) gives each
quantifier and abstract interface. Applying these results to an analytic
or geometric example requires an instance of the corresponding interface.

## Two word operations

The [generated C functions](c99/langlands_bridge_scalar.c) and the
[separate Rust implementation](rust/langlands_bridge.rs) have unsigned
64-bit inputs and return a single unsigned word. The
[C99 checker](c99/langlands_bridge_cert.c) computes an independent answer
using quotients and remainders.

* `--cell W N A B Q D` checks the digit bounds, packs
  $(A,N,N B,N Q,D)$ into the low 56 bits and carries the sign in bit 63.
  For $N=5$ the sign flips at $D=2,3$. A bad digit clears the cell while
  retaining the incoming sign. A cell can fit without satisfying a
  determinant equation. The [future observation theorem](proof/LanglandsRamanujanShtukaBridge.lean#L4154)
  shows exactly when two initial words give the same answer to every next cell.
* `--orbit N W` starts at $0\le W<N<2^{32}$. Each line supplies
  `D U K Q Y` in $[0,N)$. A successful update tests
  $D U+N=K N+1$ and $D W=Y+Q N$, then replaces $W$ by $Y$.
  The first failure sets the absorbing word $2^{32}$.
  [Character readback](proof/LanglandsRamanujanShtukaBridge.lean#L4522)
  connects this running product to the projected functions at a fixed level.

## Reproduce the checks

Run from the repository root. The first example flips the sign.
The two updates in the second example return the residue to one.

```sh
d=$(mktemp -d)
p=certificates/langlands-ramanujan/c99
cc -std=c99 -O3 -pedantic-errors -Wall -Wextra -Werror \
  "$p/langlands_bridge_scalar.c" "$p/langlands_bridge_cert.c" -o "$d/bridge"
"$d/bridge" --cell 0 5 1 1 0 2
printf '2 3 2 0 2\n3 2 2 1 1\n' | "$d/bridge" --orbit 5 1
"$d/bridge" --quick
```

Run [`./scripts/test_bridge.sh`](../../scripts/test_bridge.sh)
with a C99 compiler, Rust and `nm` for the full comparison. It checks
1,297,476,220 packet calls and 51,462,794 product calls against both
reference computations, including invalid witnesses. The finite
examples supplement the Lean proofs. The [source record](receipts/originals.json)
lists the structural roots and verification scope.

The proof, generated functions, checker and Rust module are subject to
the [academic and evaluation license](../../LICENSES/LicenseRef-NatsukiYamaguchi-Academic-NC-1.0.txt).
