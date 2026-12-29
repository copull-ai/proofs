# Zero-axiom proofs in Lean 4.36.0 and exact ISO C99 certificates

**Version 0.37** · [Catalogue](CATALOGUE_MANIFEST.json) · [Verification workflow](.github/workflows/verify-zero-axiom.yml) · [Checksums](SHA256SUMS) · [Licenses](LICENSE)

Two electrons can occupy four spin orbitals in six ways. If a Hamiltonian
only needs to agree with the original on those six basis states, how small
can we make the sum of its absolute Pauli coefficients?

Version 0.37 gives an exact answer for a [dyadic model of H₂](certificates/molecular-block-encoding/)
derived from an STO-3G calculation. A particle-number shift reduces
the sum from $63/32$ to $3/2$ hartree.
A matching lower bound proves optimality among real Pauli expansions
that agree on the two-electron sector.

The [Lean proof](certificates/molecular-block-encoding/proof/MolecularBlockEncoding.lean)
and a [single ISO C99 program](certificates/molecular-block-encoding/c99/molecular_block_cert.c)
connect SelectSwap lookup, measurement-based uncomputation and molecular
block encoding. The program checks exact arithmetic offline and
[exports circuits](#exact-kernels-nvidia-cuda-q-and-openqasm-30) for
NVIDIA CUDA-Q in C++ and Python and for OpenQASM 3.0 in Qiskit.
The [replay instructions](#replaying-the-molecular-circuits) cover both
the `qpp-cpu` and `nvidia` targets. The numerical checks report absolute
errors both before and after a common normalization, with tolerances
of $10^{-14}$ and $10^{-15}$, respectively.

```sh
./scripts/test_bounds.sh molecular-block-encoding
```

This first check uses Bash and a C99 compiler with UBSan. Across the
collection, from [autocorrelation bounds](#problem-1c) to quantum circuits,
each Lean file builds with the implicit `Init` prelude and no explicit
imports. The verifier checks that every new constant, including definitions
and generated declarations, has an empty set of axiom dependencies.
The [reproduction guide](#reproducing-the-lean-and-c99-checks) gives the
commands for individual proofs and the full collection.

[11 contributions](#merged-external-contributions) · [Proof checks](#perfect-lean-architecture) · [Quantum series](#quantum-and-reversible-circuits) · [Certificates](#certificate-catalogue) · [Collections](#pure-mathematics-physics-and-reference-editions) · [Releases](#release-history) · [Licensing](#integrity-attribution-and-licensing)

## Merged External Contributions

By **29 December 2026**, the two projects below had incorporated
**eleven contributions** by Natsuki Yamaguchi. Ten were merged through
the author's own pull requests. The bound for problem 49a was included in
a joint update to the table. All dates are in UTC.

### Analytic and combinatorial optimization

Terence Tao's [`teorth/optimizationproblems`](https://github.com/teorth/optimizationproblems)
records four bounds from this collection. The
[tracker at `493c2489c7ae`](https://github.com/teorth/optimizationproblems/tree/493c2489c7ae6dd56f355bd0479dca263d648c72)
marks all four with an asterisk, indicating its
[minimum level of verification](https://github.com/teorth/optimizationproblems/blob/493c2489c7ae6dd56f355bd0479dca263d648c72/README.md#L11-L13).
Positions count rows from the strongest end of the relevant upper- or
lower-bound table. Each problem number links to the cited row.

| Problem | Merged in | Reported bound | Position | Certificate |
| --- | --- | --- | --- | --- |
| [1c](https://github.com/teorth/optimizationproblems/blob/493c2489c7ae6dd56f355bd0479dca263d648c72/constants/1c.md#L49) · Autocorrelation | [#1547](https://github.com/teorth/optimizationproblems/pull/1547) · 27 Dec | $C_{1c}>c$, with the [79-place rational](#problem-1c) below | **1st of 15** lower bounds | [Bernstein witness](certificates/autocorrelation/) |
| [93a](https://github.com/teorth/optimizationproblems/blob/493c2489c7ae6dd56f355bd0479dca263d648c72/constants/93a.md#L24) · Positive sign uncertainty | [#1560](https://github.com/teorth/optimizationproblems/pull/1560) · 27 Dec | $C_{93}\le 190519/(200000\pi)<0.30322040602924807476$ | **1st of 14** upper bounds | [Spline and real interpretation](certificates/sign-uncertainty/SPLINE.md) |
| [97a](https://github.com/teorth/optimizationproblems/blob/493c2489c7ae6dd56f355bd0479dca263d648c72/constants/97a.md#L44) · Reciprocal Fourier constant | [#1606](https://github.com/teorth/optimizationproblems/pull/1606) · 29 Dec | $C_{97a}\ge 50000000000000/58750877409459$ | **1st of 14** lower bounds | [Fourier bound](certificates/reciprocal-fourier/) |
| [49a](https://github.com/teorth/optimizationproblems/blob/493c2489c7ae6dd56f355bd0479dca263d648c72/constants/49a.md#L112) · Three-sunflower-free capacity | [#1637](https://github.com/teorth/optimizationproblems/pull/1637) · 29 Dec | $C_{49}\ge 1.5749384658$ | **3rd of 43** lower bounds | [Original bound](https://github.com/copull-ai/proofs/blob/347b374955b8a4279525ca09f8874f16c0e3dd79/certificates/sunflower-capacity/proof/SunflowerCapacity.lean#L8694-L8696) |

The [submission for 49a](https://github.com/teorth/optimizationproblems/pull/1615)
retains its original attribution in
[the consolidated update](https://github.com/teorth/optimizationproblems/pull/1637#issuecomment-8175385784).
The value in the table is the bound recorded there on 29 December.

### Fault-tolerant quantum circuit synthesis

Unitary Foundation's [`unitaryfoundation/synthesis-challenge`](https://github.com/unitaryfoundation/synthesis-challenge)
incorporated five Hamiltonian evolution circuits and two block encodings.
The figures and levels below come from the challenge
[verifier](https://github.com/unitaryfoundation/synthesis-challenge/blob/df5c54e8e325a4b4c86b4cc6eea12bf23bf181c8/verify/verify.py#L1585-L1624)
and [frontier replay](https://github.com/unitaryfoundation/synthesis-challenge/blob/df5c54e8e325a4b4c86b4cc6eea12bf23bf181c8/verify/frontier.py#L283-L363)
at [revision `df5c54e8e325`](https://github.com/unitaryfoundation/synthesis-challenge/tree/df5c54e8e325a4b4c86b4cc6eea12bf23bf181c8),
using the [merge order](https://github.com/unitaryfoundation/synthesis-challenge/blob/df5c54e8e325a4b4c86b4cc6eea12bf23bf181c8/site/site_data.py#L415-L419)
recorded in Git. From 156 verified submissions, the challenge's
[JSON exporter](https://github.com/unitaryfoundation/synthesis-challenge/blob/df5c54e8e325a4b4c86b4cc6eea12bf23bf181c8/site/site_exports.py#L110-L125)
produced 318 rows locally. The [public board](https://unitaryfoundation.github.io/synthesis-challenge/leaderboard.json)
had 316 rows at 14:48 UTC on 29 December 2026. The two missing entries
were the block encodings below. At this revision the
[site build](https://github.com/unitaryfoundation/synthesis-challenge/actions/runs/52539318367)
failed during a [display calculation](https://github.com/unitaryfoundation/synthesis-challenge/blob/df5c54e8e325a4b4c86b4cc6eea12bf23bf181c8/site/site_pages.py#L718-L746)
([issue #548](https://github.com/unitaryfoundation/synthesis-challenge/issues/548)).

The [task leader](https://github.com/unitaryfoundation/synthesis-challenge/blob/df5c54e8e325a4b4c86b4cc6eea12bf23bf181c8/site/site_pages.py#L662-L671)
minimizes the [first ranked coordinate](https://github.com/unitaryfoundation/synthesis-challenge/blob/df5c54e8e325a4b4c86b4cc6eea12bf23bf181c8/site/site_pages.py#L649-L652)
among valid submissions. The earliest merge wins a tie. The
[Pareto frontier](https://github.com/unitaryfoundation/synthesis-challenge/blob/df5c54e8e325a4b4c86b4cc6eea12bf23bf181c8/verify/frontier.py#L145-L148)
also includes baselines and uses all three
[ranked coordinates](https://github.com/unitaryfoundation/synthesis-challenge/blob/df5c54e8e325a4b4c86b4cc6eea12bf23bf181c8/verify/frontier.py#L60-L68).

#### Block encodings

For the hydrogen chains, the error tolerance is $0.01$ hartree. Write
$T$ for the number of T gates per use and $\alpha$ for the normalization.
The three coordinates are $\alpha T$, T-depth and logical qubits. Values
of $\alpha T$ are rounded to two decimal places.

| System | Merged PR and entry · 29 Dec | T/use | T-depth | Logical qubits | α × T/use |
| --- | --- | ---: | ---: | ---: | ---: |
| H₄ chain, 8 system qubits | [#551](https://github.com/unitaryfoundation/synthesis-challenge/pull/551) · [`h4-chain-pauli-orbits`](https://github.com/unitaryfoundation/synthesis-challenge/blob/df5c54e8e325a4b4c86b4cc6eea12bf23bf181c8/submissions/h4-chain-pauli-orbits/submission.json) | 360 | 30 | 74 | 1,242.08 |
| H₈ chain, 16 system qubits | [#553](https://github.com/unitaryfoundation/synthesis-challenge/pull/553) · [`h8-chain-pauli-orbits`](https://github.com/unitaryfoundation/synthesis-challenge/blob/df5c54e8e325a4b4c86b4cc6eea12bf23bf181c8/submissions/h8-chain-pauli-orbits/submission.json) | 1,320 | 44 | 212 | 14,510.62 |

These were the first two submissions on the block-encoding track.
Each was the sole valid submission to its task and led all three
coordinates among submissions. The levels differ because the
[significance test](https://github.com/unitaryfoundation/synthesis-challenge/blob/df5c54e8e325a4b4c86b4cc6eea12bf23bf181c8/verify/frontier.py#L176-L224)
requires an earlier comparison point that
[fits the qubit budget](https://github.com/unitaryfoundation/synthesis-challenge/blob/df5c54e8e325a4b4c86b4cc6eea12bf23bf181c8/verify/frontier.py#L161-L163).

- **H₄ · Task leader · `record`.** The entry is the only point on the
  Pareto frontier. It uses 74 logical qubits, below the smallest baseline
  count of 78. No earlier point qualified for the significance test.
- **H₈ · Task leader · `significant_record`.** The entry and the
  [124-qubit Pauli-LCU baseline](https://github.com/unitaryfoundation/synthesis-challenge/blob/df5c54e8e325a4b4c86b4cc6eea12bf23bf181c8/submissions/baseline-be-h8-chain-16q-pauli-lcu/submission.json)
  form a two-point frontier. The 212-qubit entry improves both
  $\alpha T$ and T-depth against that baseline.

The [H₄](https://github.com/unitaryfoundation/synthesis-challenge/blob/df5c54e8e325a4b4c86b4cc6eea12bf23bf181c8/notes/h4-chain-pauli-orbits.md)
and [H₈](https://github.com/unitaryfoundation/synthesis-challenge/blob/df5c54e8e325a4b4c86b4cc6eea12bf23bf181c8/notes/h8-chain-pauli-orbits.md)
notes derive the shifts and give bounds on $\alpha$. The local
[number-sector proof](certificates/block-encoding/) establishes the algebraic
identities underlying this construction. The challenge verifier checks each
circuit against the specified molecular Hamiltonian.

#### Hamiltonian evolution

All four tasks have error tolerance $10^{-3}$. The ranked coordinates
for evolution are total T-count, T-depth and ancilla count. The second
ring entry minimizes T-count among submissions using no ancillas.

| Task | Merged PR and entry · 28 Dec | T-count | T-depth | Ancillas | Standing by T-count |
| --- | --- | ---: | ---: | ---: | --- |
| Heisenberg ring, 100 qubits | [#491](https://github.com/unitaryfoundation/synthesis-challenge/pull/491) · [`ring100-parallel-singlets`](https://github.com/unitaryfoundation/synthesis-challenge/blob/df5c54e8e325a4b4c86b4cc6eea12bf23bf181c8/submissions/ring100-parallel-singlets/submission.json) | 731,255,840 | 11,723,600 | 50 | Task leader (1 of 4) |
| Heisenberg ring, 100 qubits | [#492](https://github.com/unitaryfoundation/synthesis-challenge/pull/492) · [`ring100-paired-singlets`](https://github.com/unitaryfoundation/synthesis-challenge/blob/df5c54e8e325a4b4c86b4cc6eea12bf23bf181c8/submissions/ring100-paired-singlets/submission.json) | 946,117,840 | 20,640,320 | 0 | Lowest at zero ancillas (1 of 3) |
| H₄ chain, 8 qubits | [#493](https://github.com/unitaryfoundation/synthesis-challenge/pull/493) · [`h4-excitation-sweeps`](https://github.com/unitaryfoundation/synthesis-challenge/blob/df5c54e8e325a4b4c86b4cc6eea12bf23bf181c8/submissions/h4-excitation-sweeps/submission.json) | 21,844 | 2,875 | 4 | Task leader (1 of 8) |
| LiH, controlled, 8 qubits | [#494](https://github.com/unitaryfoundation/synthesis-challenge/pull/494) · [`lih-parity-echo`](https://github.com/unitaryfoundation/synthesis-challenge/blob/df5c54e8e325a4b4c86b4cc6eea12bf23bf181c8/submissions/lih-parity-echo/submission.json) | 6,221 | 1,012 | 3 | Task leader (1 of 9) |
| Stretched N₂, 10 qubits | [#495](https://github.com/unitaryfoundation/synthesis-challenge/pull/495) · [`n2-excitation-sweeps`](https://github.com/unitaryfoundation/synthesis-challenge/blob/df5c54e8e325a4b4c86b4cc6eea12bf23bf181c8/submissions/n2-excitation-sweeps/submission.json) | 15,791 | 4,726 | 1 | Task leader (1 of 3) |

For the Heisenberg ring, the [spin-exchange certificate](certificates/spin-exchange/)
derives Pauli identities and commutator estimates. Resource counts in both
tables come from the challenge evaluator.

## Perfect Lean Architecture

The [verification driver](scripts/verify_zero_axiom.c) distinguishes hypotheses
from axioms. An ordered-field law, for instance, may be an explicit hypothesis
of an axiom-free theorem. An application of the theorem still has to supply
a field satisfying that law.

| Check | What the reader can verify |
| --- | --- |
| Elaboration | Each file compiles independently with `lean -j1 -DElab.async=false`. Lexical checks restrict the declarations and options a source may introduce. |
| Module audit | `Lean.collectAxioms` returns the empty set for every constant added by the module. The driver checks the named theorems and compares declaration counts for receipts that specify synchronous elaboration. |
| Proof structure | For active proofs, `--elegance` checks resource overrides, option placement, reachability from the recorded roots and use of propositional hypotheses. |
| Kernel replay | `leanchecker --fresh` checks the compiled module. The [external check](scripts/check_export.sh) exports the transitive closure of its public theorems and submits it to `nanoda_bin` with `permitted_axioms = []`. |
| Executable arithmetic | A [source comparison](scripts/slice_verbatim.c) checks designated definitions against fresh `lean -c` output. Finite tests compare the compiled programs with reference calculations. |

### Reading a declaration record

A root is a named entry point selected for a proof. Elaboration can produce
additional public theorems. The module count also includes definitions and
generated auxiliaries. An export includes dependencies from `Init`, so different
exports may contain some of the same declarations. The source counts
include two proposition-valued instances for molecular block encoding
and three for quantum kernels, in addition to the named roots.

| Module | Roots | Source theorems | Elaborated public theorems | Module constants | Exported declarations |
| --- | ---: | ---: | ---: | ---: | ---: |
| [Molecular block encoding](certificates/molecular-block-encoding/receipts/originals.json) | 44 | 46 | 138 | 819 | 1,255 |
| [Quantum kernels](certificates/quantum-kernels/receipts/originals.json) | 8 | 11 | 94 | 607 | 1,001 |
| [Reflected factors](certificates/reflected-factors/receipts/originals.json) | 10 | 16 | 42 | 176 | 584 |
| [Block encoding](certificates/block-encoding/receipts/originals.json) | 26 | 71 | 135 | 390 | 770 |
| [Lattice phases](certificates/lattice-cohomology/receipts/originals.json) | 11 | 28 | 29 | 62 | 536 |
| [Fermion hopping](certificates/fermion-hopping/receipts/originals.json) | 8 | 31 | 40 | 99 | 462 |

## Quantum and Reversible Circuits

### Quantum Series

| Certificate | Lean 4.36.0 & ISO C99 | Runtime / Export |
| --- | --- | --- |
| [Molecular block encoding](certificates/molecular-block-encoding/) | [Proof](certificates/molecular-block-encoding/proof/MolecularBlockEncoding.lean) · [Checker and exporter](certificates/molecular-block-encoding/c99/molecular_block_cert.c) | [NVIDIA CUDA-Q & OpenQASM 3.0](#replaying-the-molecular-circuits) |
| [Quantum kernels](certificates/quantum-kernels/) | [Proof](certificates/quantum-kernels/proof/QuantumKernels.lean) · [Checker and exporter](certificates/quantum-kernels/c99/quantum_kernels_cert.c) | [NVIDIA CUDA-Q & OpenQASM 3.0](certificates/quantum-kernels/#replay-on-cuda-q-and-qiskit) |
| [Block encoding on a number sector](certificates/block-encoding/) | [Proof](certificates/block-encoding/proof/BlockEncodingShift.lean) · [Checker](certificates/block-encoding/c99/block_shift_cert.c) | C99 integer check |
| [Reflected factors](certificates/reflected-factors/) | [Proof](certificates/reflected-factors/proof/ReflectedFactorBounds.lean) · [Checker](certificates/reflected-factors/c99/reflected_factors_cert.c) | C99 integer check |
| [Fermion hopping](certificates/fermion-hopping/) | [Proof](certificates/fermion-hopping/proof/FermionHopping.lean) · [Checker](certificates/fermion-hopping/c99/fermion_hopping_cert.c) | C99 integer check |
| [Lattice phases](certificates/lattice-cohomology/) | [Proof](certificates/lattice-cohomology/proof/LatticeCohomology.lean) · [Checker](certificates/lattice-cohomology/c99/lattice_cohomology_cert.c) | C99 integer check |
| [Spin exchange and phase gadgets](certificates/spin-exchange/) | [Proof](certificates/spin-exchange/proof/SpinExchange.lean) · [Checker](certificates/spin-exchange/spin_cert.c) | C99 integer check |

We plan to add NVIDIA CUDA-Q and OpenQASM 3.0 exports in stages across
the certificates in quantum physics, quantum chemistry and reversible
logic. The separate [pure mathematics collection](pure-math/) uses Lean
proofs and, where applicable, integer checks in C99.

For mutually unbiased bases in dimension six, see the
[Tao S₆ proof](pure-math/proof/TaoS6MubCore.lean#L6969) and the
[Grassl F₆ proof](pure-math/proof/GrasslF6MubCore.lean#L7113).

### Why relative phase matters

The gates $X$ and $XZ$ both flip a classical bit. Their action on a
superposition distinguishes them. If $|\pm\rangle=(|0\rangle\pm|1\rangle)/\sqrt{2}$,
then $X|+\rangle=|+\rangle$ and $XZ|+\rangle=-|-\rangle$. These outputs
are orthogonal.

The same sign appears in Pauli multiplication. In the convention
$i^c X^x Z^z$, multiplying on the right by a word with masks $x',z'$
adds $2(z\cdot x')$ to the sum of the phase exponents modulo four.
The [Pauli calculation](certificates/spin-exchange/proof/SpinExchange.lean)
keeps this term when combining the masks.

### Exact kernels, NVIDIA CUDA-Q and OpenQASM 3.0

#### Six columns of a molecular Hamiltonian

The [molecular certificate](certificates/molecular-block-encoding/) starts
from the [Jordan–Wigner expansion](https://qiskit-community.github.io/qiskit-nature/tutorials/06_qubit_mappers.html#The-Jordan-Wigner-Mapping)
for H₂ at 0.735 Å in the STO-3G basis. Add the
[nuclear repulsion](https://qiskit-community.github.io/qiskit-nature/tutorials/01_electronic_structure.html#The-ElectronicEnergy-Hamiltonian)
to the identity coefficient and round each coefficient to the nearest
multiple of $d=3/128$ hartree. Call the resulting operator $H$.
With $N$ the occupation count, set

$$
H'=H-d\left[14(N-2I)^2+20(N-2I)\right].
$$

For two electrons the shift vanishes. For the vacuum it changes the
diagonal entry by $16d$. This freedom outside the sector reduces 15
Pauli terms to nine, with a total absolute weight of $64d$ in place of
$84d$. In particular, six Hadamard gates suffice to prepare a uniform
superposition over the 64 signed terms counted with multiplicity.

Write $P_j$ for the signed Pauli operator at address $j$ and let
$U=\mathrm{PREP}^{\dagger}\,\mathrm{SELECT}\,\mathrm{PREP}$.
Preparing and projecting the address register onto zero gives the block

$$
(\langle 0|\otimes I)\,U\,(|0\rangle\otimes I)
=\frac{1}{64}\sum_{j=0}^{63}P_j=\frac{H'}{64d}.
$$

On any two-electron state the
[projected operator](certificates/molecular-block-encoding/proof/MolecularBlockEncoding.lean#L2060)
acts as $H/(64d)$. For instance,
$|0101\rangle$ maps to $-\tfrac34|0101\rangle+\tfrac18|1010\rangle$
in the projected block. The rightmost bit is orbital zero.

The two states in this example span the ground-state block of $H$,
with matrix $d\begin{pmatrix}-48&8\\8&20\end{pmatrix}$. Its
[lower eigenvalue](certificates/molecular-block-encoding/proof/MolecularBlockEncoding.lean#L3872)
is $(-14-2\sqrt{305})d$, approximately $-1.146762$ hartree.
Rounding the input coefficients accounts for the difference of about
$0.00946$ hartree from the
[reference total energy](https://qiskit-community.github.io/qiskit-nature/tutorials/01_electronic_structure.html#Solving-the-ElectronicStructureProblem).
The circuit comparison uses the rounded model throughout.

#### Why the Pauli weight is minimal

Index rows and columns by the integer represented by the occupation bits.
The real linear functional

$$
F(A)=\tfrac12(-A_{3,3}-A_{12,12}-A_{5,5}+A_{10,10})
+\operatorname{Re} A_{10,5}
$$

only reads entries on the two-electron sector. For a diagonal Pauli
string, complementary bit patterns have equal signs if the number of
Z factors is even and opposite signs if it is odd. Exactly one of the
pairs $(3,12)$ and $(5,10)$ contributes. For any other Pauli string,
only the off-diagonal entry can contribute. Thus $|F(P)|\leq 1$ for
each of the 256 strings. Since $F(H)=(22+34+8)d$, the triangle
inequality gives a [lower bound](certificates/molecular-block-encoding/proof/MolecularBlockEncoding.lean#L2451)
of $64d$ on the sum of absolute coefficients for
every real Pauli expansion agreeing with $H$ on that sector. The nine
terms of $H'$ attain it.

#### SelectSwap and measurement feedback

In the eight-row lookup, the two high bits select a pair of rows.
The low bit controls a swap. After copying the selected value, a second
swap restores the pair before erasure. Measuring a temporary AND in
the Hadamard basis can change a relative phase. A conditional controlled Z
cancels that sign and a conditional X clears the measured qubit.
The [scalar router](certificates/molecular-block-encoding/proof/MolecularBlockEncoding.lean#L32)
records both the selected row and the sign left by the applied correction.
The C99 checker tries all $2^{23}$ valid inputs to this seven-word function.

With the work qubits initially zero, each of the two lookup outcomes
gives the same operation scaled by $1/\sqrt{2}$. The molecular circuit
uses two such measurements. Each of its
[four branch operators](certificates/molecular-block-encoding/proof/MolecularBlockEncoding.lean#L3636)
is $U/2$, so all four outcomes have probability $1/4$ and give the same normalized
state. The work qubits return to zero in every branch. The six address
qubits remain part of the output until the block projection.

The forward and reverse swaps can use a relative-phase Toffoli and its
adjoint. The [phases cancel](certificates/molecular-block-encoding/proof/MolecularBlockEncoding.lean#L1704)
across the intervening controlled operation, even when the borrowed
target starts in a superposition. The exported circuits use only
Clifford and T gates, with no angle parameters. Counting T
and its adjoint once each gives the following costs in the OpenQASM
source, before any compiler optimization.

| Circuit | Qubits | T or T† | Hadamards | Mid-circuit measurements |
| --- | ---: | ---: | ---: | ---: |
| Eight-row lookup | 7 | 16 | 8 | 0 |
| Lookup with feedback | 7 | 12 | 7 | 1 |
| Molecular block encoding | 13 | 77 | 40 | 0 |
| Molecular block encoding with feedback | 13 | 69 | 38 | 2 |

#### Replaying the molecular circuits

From the repository root, build the checker and run it in a fresh directory.

```sh
out=$(mktemp -d) &&
cc -std=c99 -O2 -pedantic-errors \
  certificates/molecular-block-encoding/c99/molecular_block_cert.c -o "$out/check" &&
(
  cd "$out" || exit 1
  ./check && ./check --report && ./check --emit
)
```

The first command in the directory succeeds silently. The second prints
a one-line summary. The third writes seven OpenQASM 3.0 programs, the
exact reference data, C++ and Python kernels, and two replay drivers.
The exporter refuses to overwrite an existing output.

For the optional simulations, set `CUDAQ_INSTALL_DIR` to the NVIDIA
CUDA-Q 0.17.0 C++ SDK directory containing `set_env.sh`. Activate a
Python environment with CUDA-Q 0.17.0 and NumPy 2.5.5. The local
run also uses Qiskit 2.6.3 and `qiskit-qasm3-import` 0.6.0. In the same
shell, run the following commands. Loading the SDK in a subshell keeps
its library paths separate from the Python installation.

```bash
(
  set -e
  cd "$out"
  (
    source "$CUDAQ_INSTALL_DIR/set_env.sh"
    nvq++ --target qpp-cpu replay.cpp -o replay
    ./replay > cpp.txt
  )
  python -B verify.py --backend qpp-cpu --cpp cpp.txt
)
```

On an NVIDIA system, the second run uses double precision for both
CUDA-Q interfaces. It needs only `exact.txt`, `kernels.hpp`, `kernels.py`,
`replay.cpp` and `verify.py`. Run these commands in their directory.

```bash
(
  set -e
  (
    source "$CUDAQ_INSTALL_DIR/set_env.sh"
    nvq++ --target nvidia --target-option fp64 replay.cpp -o replay-nvidia
    ./replay-nvidia > nvidia.txt
  )
  python -B verify.py --backend nvidia --cpp nvidia.txt
)
```

The molecular replay fixes the input address at zero and evaluates all
16 system inputs. Each column has 8,192 entries, including the rows
where a work qubit is nonzero. The sector check compares all 16 system
rows of the six two-electron columns after the address projection.
Qiskit propagates each unnormalized measurement branch separately.
CUDA-Q returns a normalized post-measurement state. Additional runs
of 128 shots per feedback circuit check the observed outcomes and
the reset of the work qubits.

The driver checks the raw values first. For the second comparison it
divides each matrix $A$ with $k$ columns by the single positive number
$\lVert A\rVert_F/\sqrt{k}$. It fits no phase and uses no separate
column scales. For a molecular branch in Qiskit the expected value of
this number is $1/2$. The raw block comparison accounts for this known
branch weight. The final JSON record gives `"status": "PASS"` only if
both comparisons pass.

The table gives maximum absolute errors in the recorded runs, rounded
up to three significant digits. Each pair lists the raw and normalized
results in that order. Entries and projected blocks are dimensionless.
The energy is the expectation in the analytic ground state of $H$.

| Simulator | Matrix entries | Two-electron block | Energy (hartree) |
| --- | ---: | ---: | ---: |
| CUDA-Q C++ and Python, `qpp-cpu` | 2.89e-15 / 2.23e-16 | 2.45e-15 / 1.40e-16 | 3.73e-15 / 1.78e-17 |
| CUDA-Q C++ and Python, `nvidia` on Tesla T4 | 3.22e-15 / 2.46e-16 | 2.67e-15 / 1.68e-16 | 4.08e-15 / 6.75e-17 |
| OpenQASM 3.0 in Qiskit | 5.22e-15 / 3.35e-16 | 4.89e-15 / 3.34e-16 | 7.48e-15 / 5.10e-16 |

Even a uniform rounding of the Hadamard coefficient affects the norm.
Suppose the square root and reciprocal in $1/\sqrt{2}$ each incur
relative error at most $u=2^{-53}$. Over 40 Hadamards, the relative
scale error from these coefficients alone is bounded by
$((1+u)/(1-u))^{40}-1<8.89\times10^{-15}$. A simulator also rounds
phase factors, additions and products. The exact integer checks do
not use floating-point amplitudes.

#### Exact gate arithmetic and the temporary AND

The [circuit certificate](certificates/quantum-kernels/) represents
matrix entries by four integers and a power of two. With
$\omega=e^{i\pi/4}$, the entry is

$$
\frac{a+b\omega+c\omega^2+d\omega^3}{2^h}
\quad (a,b,c,d\in\mathbb Z,\ h\in\mathbb N).
$$

The relations $\omega^4=-1$ and $\sqrt{2}=\omega-\omega^3$ give
$1/\sqrt{2}=(\omega-\omega^3)/2$. Thus a Hadamard gate and the
phase $\omega$ of a T gate both admit exact arithmetic in this basis.

For a circuit with $h$ Hadamard gates, let $V$ be the matrix of
numerators. The [column identity](certificates/quantum-kernels/proof/QuantumKernels.lean#L2182)
$V^\dagger V=4^h I$ gives unitarity after division by $2^h$.
The [word-level theorem](certificates/quantum-kernels/proof/QuantumKernels.lean#L2280)
covers every finite instruction stream, including the empty stream. It
distinguishes an invalid opcode from a valid zero entry.

The [C99 certifier](certificates/quantum-kernels/c99/quantum_kernels_cert.c)
exports NVIDIA CUDA-Q kernels in C++ and Python, OpenQASM 3.0 circuits and
an exact reference for each matrix. For 23 static circuits on one to three
qubits, the test compares 90 basis columns, or 452 complex entries. It
compares both the operators and the states obtained from basis inputs,
without fitting a global phase. At an absolute tolerance of $10^{-15}$,
the largest errors were $3.28\times10^{-16}$ or less for CUDA-Q and
$4.45\times10^{-16}$ or less for Qiskit.

The [temporary AND](certificates/quantum-kernels/proof/QuantumKernels.lean#L2414)
illustrates why phase matters. Measuring the work qubit in the Hadamard
basis with outcome $m$ multiplies the amplitude of input $a,b$ by
$(-1)^{mab}/\sqrt{2}$. When $m=1$, a controlled Z cancels the sign
and X resets the work qubit. Both unnormalized branch maps are
$x\mapsto(x,0)/\sqrt{2}$, each with eight rows and four columns.
Evolving the imported OpenQASM branches in Qiskit gave
a maximum entry error below $6.67\times10^{-16}$. Each of three sampling
runs, in CUDA-Q C++, CUDA-Q Python and Qiskit, observed both outcomes
in 128 trials with no errors in the recovered data or work bit.

To reproduce the comparisons on Linux, activate the CUDA-Q 0.17.0 C++ SDK
and a Python 3.12 environment with CUDA-Q 0.17.0, Qiskit 2.6.3,
`qiskit-qasm3-import` 0.6.0 and NumPy 2.5.5. Run the following block from
the repository root. The C++ replay uses the `qpp-cpu` simulator.
The `env` invocation lets Python load the libraries packaged with
its CUDA-Q bindings.

```sh
(
  set -e
  build=$(mktemp -d)
  cc -std=c99 -O2 -pedantic-errors \
    certificates/quantum-kernels/c99/quantum_kernels_cert.c -o "$build/check"
  cd "$build"
  ./check --report
  ./check --emit
  nvq++ --target qpp-cpu replay.cpp -o replay
  ./replay > cpp.txt
  env -u LD_LIBRARY_PATH python -B verify.py --cpp cpp.txt
)
```

The exporter writes its files under the temporary build directory. The
[standard C99 tests](#run-the-c99-checks) also check export
consistency and refusal to overwrite an existing export.

### Quantum Congruent Proofs

A congruent proof connects a mathematical action with the value decoded
from a finite computation. Consider an integer $x$ and its residue
$0\le y<m$ modulo a positive integer $m$. Then $x=y$ if and only if
$0\le x<m$. A bound along a trajectory can supply this condition at
every step. A similar question arises when decoding signs, phase
exponents and work registers.

| Criterion | Question about the theorem |
| --- | --- |
| M1 · Law | Which algebraic identity governs the calculation, and over what types? |
| M2 · Boundary | Which hypothesis is necessary, or where does the conclusion fail? |
| M3 · Quantification | Which inputs, lengths and intermediate steps are covered? |
| M4 · Physical action | What is computed or preserved on the stated domain? |
| M5 · Word computation | Which scalar function implements the transition? |
| M6 · Exact readout | What does each admitted input decode to, and what happens to the work register? |
| M7 · Connection | How does the physical law imply the decoded result for the same data? |

The three examples below were introduced in v0.35. Each C99 checker includes
one unmodified scalar function emitted by Lean.

#### Block encoding on a number sector

The [sector calculation](certificates/block-encoding/) writes $A$ for twice
the original Hamiltonian and $A'$ for its centered form. For a state $v$
satisfying $Nv=nv$ and $NXv=XNv$, where $X$ is the one-body correction,
the shift gives $A'v=Av$ under the stated linearity assumptions.

A reversible lookup selects a sign. Within a row it uses the identity
$af\oplus bg=(a\oplus g)(b\oplus f)\oplus ab\oplus fg$ and reverses the two
changes of basis. The word function `pulse` interprets each of eight `UInt64`
inputs by its nonzero indicator. It forms the phase from the flipped data
bit and restores the initial work bit. The Pauli implementation starts with
zero work.

For a finite branch sum, let $U_j$ denote the decoded action and $T_j$ the
ideal signed action. The [residual theorem](certificates/block-encoding/proof/BlockEncodingShift.lean#L944)
gives

$$
Av-\sum_j p_j U_jv=A'v-\sum_j p_j T_jv .
$$

Suppose a size function $s$ bounds the residual by $\delta$. For $B\ge0$,
let $w$ be a linear functional with $w(y)\le B\,s(y)$ for every vector
$y$ and $\lvert w(T_jv)\rvert\le1$ for each branch used. The
[witness theorem](certificates/block-encoding/proof/BlockEncodingShift.lean#L1038)
then gives $\sum_j\lvert p_j\rvert\ge w(Av)-\delta B$.

#### Reflected factors

For the two-body matrix in a reflected double factorization, consider a
particle-number shift $xu^\top+ux^\top$. Here $u$ is the vectorized
identity and $n=u^\top u$. The scaled projection $P=nI-uu^\top$
satisfies $Pu=0$, so [projecting on both sides](certificates/reflected-factors/proof/ReflectedFactorBounds.lean#L158)
removes the shift.

How should a rounding error in one factor affect the choice of its
partner? For rows $A,B$, put $X=cA+sB$ and $Y=cB-sA$ with $c^2+s^2=1$
and $s\ne 0$. If rounding gives $X+E$, use $Y+(c/s)E$ as the second
target. Before rounding that target, the [change in the Gram matrix](certificates/reflected-factors/proof/ReflectedFactorBounds.lean#L209) is

$$
\frac{B^\top E+E^\top B}{s}+\frac{E^\top E}{s^2}.
$$

The terms involving $A$ cancel because $sX+cY=B$. An
[example](certificates/reflected-factors/proof/ReflectedFactorBounds.lean#L220)
shows the cross term that remains without compensation.

A [pair of reflections](certificates/reflected-factors/proof/ReflectedFactorBounds.lean#L236)
shares an inactive weight $z$. Reversing the active sign on one side
of the second reflection cancels the terms quadratic in the active
operator $D$, leaving $(4z^2-2z)I-4zD$. At $z=1/2$ the pair contributes $-2D$
before multiplication by its common weight.

For a fixed decoded probability law, let $p_0$ be the mass of the
linear branch. Let $p_j$ and $z_j$ be the mass and conditional inactive
fraction of each positive quadratic branch $j\in J_+$. Negative
quadratic branches have zero linear response. Under the
[closed-shell hypotheses](certificates/reflected-factors/proof/ReflectedFactorBounds.lean#L364),
the normalization $\alpha$ satisfies

$$
\alpha\left(p_0+4\sum_{j\in J_+}p_j z_j(1-z_j)\right)\ge e-\delta.
$$

Here $e$ is half the energy difference between the two test
states and $\delta$ bounds the error for each state. The
[digit calculation](certificates/reflected-factors/proof/ReflectedFactorBounds.lean#L413)
adds $4pza$ to an accumulator below $2^{60}$ for three unsigned
16-bit digits $p,z,a$. For finite digit lists, the
[weighted sum](certificates/reflected-factors/proof/ReflectedFactorBounds.lean#L469)
is four times the product of the three decoded values. The
[readout theorem](certificates/reflected-factors/proof/ReflectedFactorBounds.lean#L506)
applies the same bound to the resulting table.

#### Lattice phases

[Edge labels](certificates/lattice-cohomology/) given by the XOR of endpoint
spins telescope along arbitrary walks. For four edge bits the two-sign formula
for the square energy holds exactly when their XOR vanishes. This statement
concerns integer exponents before reduction modulo a phase period.

The scalar function `plaquetteWord` accepts the 32 addresses encoding four
spins and a work bit. Every larger address returns the rejection code $2^{25}$.
Assume $T_0(v)=v$ and $T_j(T_i(v))=T_{i+j}(v)$ for the integer action on
amplitudes. Starting with zero work,
[`phaseCongruence`](certificates/lattice-cohomology/proof/LatticeCohomology.lean#L390)
returns the original spins and zero work and acts on the amplitude by the
total energy of any finite sequence of squares and pairs sharing an edge.

#### Fermion hopping

For [one fixed bond](certificates/fermion-hopping/), a basis change $W$ over
the Gaussian integers satisfies $W^\dagger W=2I$. The calculation uses
signed quarter turns in the same eigenbasis. The scalar function `hopWord`
takes seven Boolean values encoded as `UInt64` digits. Its output work bit
equals the input bit exactly when uncomputation is enabled or the two
occupations agree.

Starting with zero work and enabling uncomputation,
[`hoppingEvolution`](certificates/fermion-hopping/proof/FermionHopping.lean#L316)
identifies every entry of $W^\dagger(\prod_j D_j)W$ with twice the corresponding
decoded amplitude for any finite pulse list. It proves particle number
conservation and clean work at the same time. The factor of two comes from
the normalization of $W$.

## Certificate Catalogue

The theorem links below give the hypotheses and quantifiers. Each directory
also records the inputs, the scope of the calculation and instructions for
checking it.

### Analysis and optimization

| Result | Where to start | Scope |
| --- | --- | --- |
| [Barnard–Steinerberger autocorrelation](certificates/autocorrelation/) | [All shifts](certificates/autocorrelation/proof/BarnardSteinerbergerComplete.lean#L11946) · [Witness](certificates/autocorrelation/witness.json) · [Bernstein check](certificates/autocorrelation/verify_1c_bernstein_and_smoothing.c) | A single continuous density exceeds the 79-place threshold at every shift in $[0,1]$. Lean checks formal integrals. The [real interpretation](certificates/autocorrelation/#interpretation-over-the-reals) is given separately. |
| [Erdős minimum overlap](certificates/erdos-overlap/) | [Every shift](certificates/erdos-overlap/proof/ErdosOverlapPure.lean#L2445) | A 768-cell example has maximum overlap below $0.3808713669$. Linear interpolation uses 1,535 interior knots and two zero boundary values. |
| [Sign uncertainty in one dimension](certificates/sign-uncertainty/) | [Spline sign inequalities](certificates/sign-uncertainty/proof/SignUncertaintySplineRecord.lean#L8133) · [Real interpretation](certificates/sign-uncertainty/SPLINE.md) · [Hermite example](certificates/sign-uncertainty/#the-hermite-certificate) | For a spline with 64 pieces on $[0,16]$, Lean proves the sign conditions in an ordered field with trigonometric laws. A separate Fourier argument gives $C_{93}\le 190519/(200000\pi)<0.3032204061$. |
| [Reciprocal Fourier constant](certificates/reciprocal-fourier/) | [Both inequalities](certificates/reciprocal-fourier/proof/ReciprocalFourierBound.lean#L20343) · [C99 check](certificates/reciprocal-fourier/verify.c) | For an ordered field with trigonometric and real-line integration laws, $\mathcal C^+(4)\le 58750877409459/50000000000000$ and $C_{97a}\ge 50000000000000/58750877409459$. |
| [Lieb–Oxford bounds](certificates/lieb-oxford/) | [Screening inequalities](certificates/lieb-oxford/proof/LiebOxfordConstant.lean) | A coefficient below $1.448311$ for $N\rho_0^{1/3}$ under a density cap $\rho_0$, and one below $1.632142$ for the local cloud comparison. The analytic interpretation requires separate hypotheses. |
| [Powered descent](certificates/rocket-landing/) | [Dual bound](certificates/rocket-landing/proof/GFoldLosslessSOCP.lean#L919) · [Interval checks](certificates/rocket-landing/proof/GFoldLosslessSOCP.lean#L5004) · [Propellant bound](certificates/rocket-landing/proof/GFoldLosslessSOCP.lean#L6214) | For a 32-step model over an order-complete field, acceptance by the interval checker implies a propellant cost below 1.0001 times a positive lower bound. |

The overlap and Hermite examples illustrate verification methods.
Their problem pages record stronger bounds.

### Combinatorics, algebra and number theory

| Result | Where to start | Scope |
| --- | --- | --- |
| [Three-sunflower-free capacity](certificates/sunflower-capacity/) | [Capacity theorem](certificates/sunflower-capacity/proof/SunflowerCapacity.lean#L67286-L67291) · [C99 check](certificates/sunflower-capacity/verify.c) | Let $f(n)$ be the maximum size of a three-sunflower-free family of subsets of $[n]$. For [all sufficiently large $n$](certificates/sunflower-capacity/proof/SunflowerCapacity.lean#L1652-L1655), $f(n)>1.5861010844^n$. The [strict cut](certificates/sunflower-capacity/proof/SunflowerCapacity.lean#L108-L110) gives $C_{49}=\limsup_{n\to\infty} f(n)^{1/n}>15861010844/10000000000=1.5861010844$. |
| [Hadamard matrices of orders 2396 and 2572](certificates/hadamard/) | [2396](certificates/hadamard/proof/Hadamard2396.lean#L2451) · [2572](certificates/hadamard/proof/Hadamard2572.lean#L2210) | Lean checks the arrays of Robert Hanson and [Kishan](certificates/hadamard/#attribution) and proves existence and the row Gram identities over any commutative ring. Order 2676 is outside their scope. |
| [Dense polynomial with a sparse square](certificates/dense-polynomial/) | [Exact construction](certificates/dense-polynomial/proof/DensePolynomial.lean#L2717) | All coefficients through degree $n=612628193639826002555000001$ are nonzero integers. The square has at most $M=24743548048837$ nonzero coefficients, with $M^2<n$. |
| [Degree and sensitivity](certificates/degree-sensitivity/) | [Degree bounds](certificates/degree-sensitivity/proof/DegreeSensitivity.lean) | Lower bounds on Boolean sensitivity for degrees 2 through 16 and $B_{3^k}\ge6^k$ for every natural $k$. |
| [Sum and product sets](certificates/sum-product/) | [Solymosi’s bound](certificates/sum-product/proof/SolymosiSumProduct.lean) | For $n\ge1$ distinct positive integers with sumset and product set sizes at most $m$, $n^4\le(1+\lfloor\log_2 n\rfloor)m^3$. |
| [Class group](certificates/class-group/) | [Three classes](certificates/class-group/proof/ClassGroupRank11Rank3.lean) | For discriminant $-34445223587$, the lattice certificates give 11-rank at least three under the ideal class interpretation. |
| [Euler factors and Monsky matrices](certificates/euler-hasse-selmer/) | [Coefficients](certificates/euler-hasse-selmer/proof/UnifiedBSDCrystal.lean#L1679) · [Hasse test](certificates/euler-hasse-selmer/proof/UnifiedBSDCrystal.lean#L2490) · [Prime case](certificates/euler-hasse-selmer/proof/UnifiedBSDCrystal.lean#L3159) | Formal Euler coefficients are multiplicative on coprime indices. The integer test decides $a^2\le 4p$. For primes $p\equiv3\pmod 8$, the single-prime Monsky matrix has trivial kernel. |

### Circuits and quantum models

| Result | Where to start | Scope |
| --- | --- | --- |
| [Molecular block encoding](certificates/molecular-block-encoding/) | [Sector projection](certificates/molecular-block-encoding/proof/MolecularBlockEncoding.lean#L2060) · [C99 check and exporter](certificates/molecular-block-encoding/c99/molecular_block_cert.c) | SelectSwap lookup with measurement feedback and a minimum sum of absolute Pauli coefficients for a two-electron H₂ model. |
| [Quantum kernels](certificates/quantum-kernels/) | [Local matrices](certificates/quantum-kernels/proof/QuantumKernels.lean#L2239) · [C99 check and exporter](certificates/quantum-kernels/c99/quantum_kernels_cert.c) | Exact Clifford and T gates, signed Pauli transport and measurement feedback on a temporary AND. |
| [Block encoding](certificates/block-encoding/) | [Sector shifts and lookup](certificates/block-encoding/proof/BlockEncodingShift.lean) · [C99 check](certificates/block-encoding/c99/block_shift_cert.c) | Sector invariance, reversible signed lookup, residual transfer and a conditional dual bound. |
| [Reflected factors](certificates/reflected-factors/) | [Projection and compensation](certificates/reflected-factors/proof/ReflectedFactorBounds.lean#L147) · [C99 check](certificates/reflected-factors/c99/reflected_factors_cert.c) | Two-sided projection removes number shifts. Compensated rounding cancels the cross terms involving the first factor. A dual bound applies at fixed probabilities and signs. |
| [Lattice phases](certificates/lattice-cohomology/) | [Cycles and counters](certificates/lattice-cohomology/proof/LatticeCohomology.lean) · [C99 check](certificates/lattice-cohomology/c99/lattice_cohomology_cert.c) | Closed walks, four- and seven-edge energies, and exact phase composition for finite tile sequences. |
| [Fermion hopping](certificates/fermion-hopping/) | [Basis change and phases](certificates/fermion-hopping/proof/FermionHopping.lean) · [C99 check](certificates/fermion-hopping/c99/fermion_hopping_cert.c) | Two-site matrix entries over Gaussian integers for a sequence of signed quarter turns, with particle number conservation and work-bit restoration. |
| [Spin exchange and phase gadgets](certificates/spin-exchange/) | [Pauli and commutator bounds](certificates/spin-exchange/proof/SpinExchange.lean) · [C99 check](certificates/spin-exchange/spin_cert.c) | Signed binary Pauli multiplication, nested commutator norm bounds, reversible phase-gadget bit identities, and 100-site Heisenberg ring gate and error tallies. |
| [EPFL circuits](certificates/epfl/) | [Results and verification](certificates/epfl/README.md) · [Six proofs](certificates/epfl/proof/) | CAVLC, 42 LUT6 at depth 5. Voter, 2,964 MAJ3 at depth 25. Square, 1,752 LUT6 at depth 115. Ten separate size or depth minima in the single-output LUT6 model. The minima apply to the stated single-output problems. |
| [EPFL majority-inverter networks](certificates/epfl-mig/) | [Networks and verification](certificates/epfl-mig/README.md) · [Arithmetic proof](certificates/epfl-mig/proof/ArithmeticCircuits.lean) | Eight majority-inverter networks total 151,767 gates against 197,201 in the fixed reference profile, a reduction of 45,434 gates, checked by exhaustive C99 evaluation or LRAT refutations. |

### Problem 1c

The rational threshold from the [autocorrelation certificate](certificates/autocorrelation/) is

```text
c = 0.4103781957225154566209597054434251857438050263112890056497048678810129421334635
```

The witness has an atom at the origin and 18 polynomial pieces of degree at
most 32. With $\varepsilon=10^{-80}$,
the smoothed probability density $F$ satisfies

$$
\int_{\mathbb R} F(x)F(x+t)\,dx\ \ge\
(1-\varepsilon)(c+\varepsilon)
=c+\varepsilon(1-c-\varepsilon)>c
\qquad (0\le t\le 1).
$$

Both endpoints are included. Run `./scripts/test_acorr.sh` to check all 71 Bernstein subintervals in C99.

## Pure Mathematics, Physics, and Reference Editions

The 128 Lean files have 126 distinct file digests. The 59 active files include
30 in `certificates/` and 29 in `pure-math/`. The 63 archived editions contain
69 Lean files across `selected/` (36), `physics/` (30) and `industrial-classic/` (3).
See the [edition guide](docs/editions.md) for a description of the examples,
their tests and their limits.

* [Pure mathematics](pure-math/) contains 29 proofs, a topic index and
  seven C99 companions. The [handwritten scalar adapter](pure-math/c99/scalar_shim.h)
  belongs to the trusted computing base for running those companions.
* [Selected editions](selected/) and [physics](physics/) include minimal
  algebraic and structural examples alongside longer developments. A
  package's `proof/scope.json` and theorem statements specify its reach.
  The C examples illustrate individual operations. For instance, the
  [R65 example](selected/@20-lab-m20/src/kernels.c#L10-L20) computes a
  rounded integer update used in the proof.
* [Reference implementations](industrial-classic/) include handwritten
  C and Rust. The model proofs do not establish compiler-output
  equivalence, hardware constant-time behavior or physical memory erasure.

### Other proofs to read

* **Mutually unbiased bases in dimension six.** The
  [Tao S₆ proof](pure-math/proof/TaoS6MubCore.lean#L6969) excludes a
  third basis through the indicated orbit. The
  [Grassl F₆ proof](pure-math/proof/GrasslF6MubCore.lean#L7113)
  excludes a fourth basis through the Fourier matrix class. Both files
  construct examples of their ordered fields. The Grassl
  proof here does not cover the general two-parameter Fourier family.
* **Directed tori in three dimensions.** [Knuth's cycle problem](pure-math/proof/Knuth.lean#L6016)
  has a decomposition into three Hamiltonian cycles exactly for $m\ge3$
  among $m\ge2$. The [catalogue](pure-math/#finite-constructions)
  credits earlier formal proofs.
* **Renormalization.** [R65](selected/@20-lab-m20/proof/R65.lean#L22241)
  constructs a normalized fixed point, encloses a spatial scale and an
  expanding eigenvalue, and bounds a Schur quotient in the file's
  completion of a series space.
* **A short example.** [E1033](pure-math/proof/E1033.lean#L28)
  gives a 23-vertex counterexample to a triangle degree-sum threshold.

## Release History

Dates for earlier releases link to their original commits. Each source link
opens the current copy of a file first added in that release.

| Version | Date (UTC) | Results | Selected Lean sources and C99 programs |
| --- | --- | --- | --- |
| v0.37 | 2026-12-29 | SelectSwap lookup with measurement feedback and block encoding of a two-electron molecular Hamiltonian. | [MolecularBlockEncoding.lean](certificates/molecular-block-encoding/proof/MolecularBlockEncoding.lean) · [molecular_block_cert.c](certificates/molecular-block-encoding/c99/molecular_block_cert.c) |
| v0.36 | [2026-12-29](https://github.com/copull-ai/proofs/commit/d259f5f6559ee3c3d094f243cd442639eeca72f8) | Exact quantum kernels, compensated rounding of reflected factors and a lower bound of $1.5861010844$ for three-sunflower-free capacity. | [QuantumKernels.lean](certificates/quantum-kernels/proof/QuantumKernels.lean) · [quantum_kernels_cert.c](certificates/quantum-kernels/c99/quantum_kernels_cert.c)<br>[ReflectedFactorBounds.lean](certificates/reflected-factors/proof/ReflectedFactorBounds.lean) · [reflected_factors_cert.c](certificates/reflected-factors/c99/reflected_factors_cert.c) |
| v0.35 | [2026-12-29](https://github.com/copull-ai/proofs/commit/9a291e56413eb563bf17cc64ad5cde314a2d8ee5) | Number-sector shifts, lattice phases and two-site hopping. | [BlockEncodingShift.lean](certificates/block-encoding/proof/BlockEncodingShift.lean) · [block_shift_cert.c](certificates/block-encoding/c99/block_shift_cert.c)<br>[LatticeCohomology.lean](certificates/lattice-cohomology/proof/LatticeCohomology.lean) · [lattice_cohomology_cert.c](certificates/lattice-cohomology/c99/lattice_cohomology_cert.c)<br>[FermionHopping.lean](certificates/fermion-hopping/proof/FermionHopping.lean) · [fermion_hopping_cert.c](certificates/fermion-hopping/c99/fermion_hopping_cert.c) |
| v0.34 | [2026-12-28](https://github.com/copull-ai/proofs/commit/820f7604769ddb1f3f60c1e9ca75aab7ca4ee3b9) | Eight majority-inverter networks with 45,434 fewer gates in total, and spin-exchange bounds. | [ArithmeticCircuits.lean](certificates/epfl-mig/proof/ArithmeticCircuits.lean) · [product_cert.c](certificates/epfl-mig/arithmetic/product_cert.c)<br>[SpinExchange.lean](certificates/spin-exchange/proof/SpinExchange.lean) · [spin_cert.c](certificates/spin-exchange/spin_cert.c) |
| v0.33 | [2026-12-28](https://github.com/copull-ai/proofs/commit/7f9fcc250ff68fd20f6278cc2e6dbc36a1bd8489) | Euler factors, the Hasse test and the kernel of a single-prime Monsky matrix. | [UnifiedBSDCrystal.lean](certificates/euler-hasse-selmer/proof/UnifiedBSDCrystal.lean) · [bsd_euler_selmer_cert.c](certificates/euler-hasse-selmer/bsd_euler_selmer_cert.c) |
| v0.32 | [2026-12-28](https://github.com/copull-ai/proofs/commit/347b374955b8a4279525ca09f8874f16c0e3dd79) | A lower bound of $1.5749384658$ for three-sunflower-free capacity. | [SunflowerCapacity.lean](certificates/sunflower-capacity/proof/SunflowerCapacity.lean) · [verify.c](certificates/sunflower-capacity/verify.c) |
| v0.31 | [2026-12-28](https://github.com/copull-ai/proofs/commit/576578998ba19020bc11fbba1f998a4a8b4a4b6b) | A reciprocal Fourier bound at $A=4$. | [ReciprocalFourierBound.lean](certificates/reciprocal-fourier/proof/ReciprocalFourierBound.lean) · [verify.c](certificates/reciprocal-fourier/verify.c) |
| v0.30 | [2026-12-27](https://github.com/copull-ai/proofs/commit/f99f521b403abdc554bfe8ef61eec896c46ab5ae) | EPFL circuit bounds, Boolean sensitivity, Lieb–Oxford screening, sumsets and product sets, and a class group of 11-rank at least three. | [LowerBounds.lean](certificates/epfl/proof/LowerBounds.lean) · [check.c](certificates/epfl/formal/lower/check.c)<br>[DegreeSensitivity.lean](certificates/degree-sensitivity/proof/DegreeSensitivity.lean) · [degree_sensitivity_cert.c](certificates/degree-sensitivity/degree_sensitivity_cert.c)<br>[LiebOxfordConstant.lean](certificates/lieb-oxford/proof/LiebOxfordConstant.lean) · [lieb_oxford_cert.c](certificates/lieb-oxford/lieb_oxford_cert.c)<br>[SolymosiSumProduct.lean](certificates/sum-product/proof/SolymosiSumProduct.lean) · [sum_product_energy_check.c](certificates/sum-product/sum_product_energy_check.c)<br>[ClassGroupRank11Rank3.lean](certificates/class-group/proof/ClassGroupRank11Rank3.lean) · [class_group_rank_check.c](certificates/class-group/class_group_rank_check.c) |
| v0.29 | [2026-12-26](https://github.com/copull-ai/proofs/commit/4cb63c8b7a0ed6b3c0b7e1a31794e1e9b5851eb2) | A 64-piece spline for sign uncertainty and interval certificates for powered descent. | [SignUncertaintySplineRecord.lean](certificates/sign-uncertainty/proof/SignUncertaintySplineRecord.lean) · [verify_93_spline_record.c](certificates/sign-uncertainty/verify_93_spline_record.c)<br>[GFoldLosslessSOCP.lean](certificates/rocket-landing/proof/GFoldLosslessSOCP.lean) · [gfold_flight_gate.c](certificates/rocket-landing/c99/gfold_flight_gate.c) |
| v0.28 | [2026-12-26](https://github.com/copull-ai/proofs/commit/48888a0d209e351c619f125962f9de94eb2481d4) | An autocorrelation bound at every shift, a dense polynomial with sparse square, minimum overlap and a Hermite sign certificate. | [BarnardSteinerbergerComplete.lean](certificates/autocorrelation/proof/BarnardSteinerbergerComplete.lean) · [acorr_complete_check.c](certificates/autocorrelation/acorr_complete_check.c)<br>[DensePolynomial.lean](certificates/dense-polynomial/proof/DensePolynomial.lean) · [check.c](certificates/dense-polynomial/check.c)<br>[ErdosOverlapPure.lean](certificates/erdos-overlap/proof/ErdosOverlapPure.lean) · [overlap_check.c](certificates/erdos-overlap/overlap_check.c)<br>[SignUncertaintyHermiteFull.lean](certificates/sign-uncertainty/proof/SignUncertaintyHermiteFull.lean) · [SignUncertaintyHermiteFull_kernel.c](certificates/sign-uncertainty/SignUncertaintyHermiteFull_kernel.c) |
| v0.27 | [2026-12-26](https://github.com/copull-ai/proofs/commit/cb61c01baf11ddaef98d0e00040c297018fd902e) | Hadamard matrices of orders 2396 and 2572 and an autocorrelation witness. | [Hadamard2396.lean](certificates/hadamard/proof/Hadamard2396.lean)<br>[Hadamard2572.lean](certificates/hadamard/proof/Hadamard2572.lean)<br>[BarnardSteinerbergerLBChecked.lean](certificates/autocorrelation/proof/BarnardSteinerbergerLBChecked.lean) · [acorr_check.c](certificates/autocorrelation/acorr_check.c) |
| v0.26 | [2026-12-26](https://github.com/copull-ai/proofs/commit/6841051fb583596aa56b5c671d104d9f3c039cc5) | The Grassl obstruction for the Fourier matrix in dimension six, ordered-field models and verbatim comparison of generated functions. | [GrasslF6MubCore.lean](pure-math/proof/GrasslF6MubCore.lean) · [grassl_f6_mub_cert.c](pure-math/c99/grassl_f6_mub_cert.c)<br>[slice_verbatim.c](scripts/slice_verbatim.c) |
| v0.25 | [2026-12-25](https://github.com/copull-ai/proofs/commit/867b4823b4c8408e5e974158c8212d858252396e) | The Tao matrix in dimension six, the directed torus classification, a quartic query construction and C99 verification tools. | [TaoS6MubCore.lean](pure-math/proof/TaoS6MubCore.lean) · [tao_s6_mub_cert.c](pure-math/c99/tao_s6_mub_cert.c)<br>[OpenAiQuarticQueryCore.lean](pure-math/proof/OpenAiQuarticQueryCore.lean) · [openai_quartic_query_cert.c](pure-math/c99/openai_quartic_query_cert.c)<br>[verify_zero_axiom.c](scripts/verify_zero_axiom.c) |

## Reproducing the Lean and C99 Checks

### Reproduce the Lean checks

Use x86-64 Linux, Bash 4.3 or later, a C99 compiler, GNU coreutils and
standard POSIX tools. Install the
[official Lean 4.36.0 binaries](https://github.com/leanprover/lean4/releases/tag/v4.36.0)
once with [elan](https://github.com/leanprover/elan).

```sh
elan toolchain install leanprover/lean4:v4.36.0
```

The [toolchain file](lean-toolchain) selects this version. Its Linux
distribution includes `leanchecker`, `leanexport` (lean4export 3.1.0) and
[`nanoda_bin` 0.4.17](https://github.com/ammkrn/nanoda_lib/tree/4c544ed4099c8227f07d5de77ad1e69fb0740a27).
These checks use the tools in the distribution and the source files in this repository.

Run the commands below from the repository root. Build products go into
a temporary directory. If `/tmp` disallows execution, set `TMPDIR` to an
absolute path on a writable filesystem that permits it.

To check the molecular example and the related quantum certificates, run

```sh
./scripts/recheck.sh --strict-lexical --elegance \
    certificates/molecular-block-encoding certificates/quantum-kernels \
    certificates/block-encoding certificates/reflected-factors
```

For a short example, use `./scripts/recheck.sh physics/P01-lab-p01`.
For larger runs, choose the relevant collection.

| Selection | Command |
| --- | --- |
| All 30 files in `certificates/` | `./scripts/recheck.sh` |
| All 29 files in `pure-math/` | `./scripts/recheck.sh --strict-lexical --elegance pure-math` |
| Both collections and the 63 archived editions | `./scripts/recheck.sh --all` |

The default run is serial. Allow several hours, 16 GiB of RAM and a hard
stack limit of at least 128 MiB. With `--jobs N` alone, the wrapper limits
concurrency to one worker per 16 GiB of available memory and falls back
to a single worker when it cannot read the estimate. Both default forms
enable `--strict-lexical --elegance`. For explicit paths, specify the flags
as shown above.

The [driver](scripts/verify_zero_axiom.c) runs `leanchecker` before exporting
the transitive closure of the public theorems. The
[export script](scripts/check_export.sh) checks tool versions and the axiom
policy. The [full CI run](.github/workflows/verify-zero-axiom.yml) applies
these checks to all 59 active files. For the archived editions it runs
the module audit and `leanchecker`. The optional `--all` command extends
external replay to the archive.

### Run the C99 checks

These tests use Bash, GNU coreutils, `cmp`, `grep`, `sed`, `gzip` and a C99
compiler with UndefinedBehaviorSanitizer. The powered-descent tests require
GCC on Linux with AddressSanitizer and the GNU binutils `ld` and `nm`.
The scalar adapter test also runs a freestanding 32-bit x86 executable.

```sh
./scripts/test_scalar_shim.sh
./scripts/test_acorr.sh
bash certificates/autocorrelation/test_complete.sh
./scripts/test_certificates.sh
./scripts/test_sign_spline.sh
./scripts/test_rocket.sh
./scripts/test_bounds.sh
sh certificates/epfl/verify.sh
sh certificates/epfl/verify.sh --ubsan
sh certificates/epfl-mig/replay.sh short
SANITIZE=1 sh certificates/epfl-mig/replay.sh short
```

The [extended EPFL checks](certificates/epfl/#independent-checks) also use
Berkeley ABC. In the majority-inverter replay, `short` samples two groups
of inputs to `log2`. Omit `short` to cover all $2^{32}$ inputs.

Several checkers embed scalar definitions from `lean -c`. The
[comparison program](scripts/slice_verbatim.c#L164-L181) matches signatures
and bodies line by line after the initial linkage macro. Elaboration can
change the numbering of local variables in generated C. Both CI paths use
the same [settings for each module](.github/ci/slices.sh). The
[lattice example](certificates/lattice-cohomology/#reproduction) uses
synchronous elaboration. The [sector example](certificates/block-encoding/#reproduction)
uses the default elaborator with one worker.
Parsers, arithmetic adapters and handwritten reference calculations remain
part of the trusted code for the executable checks. Lean checks the proofs
independently of these programs.

### Continuous integration

Every run checks repository hygiene, tracked file digests and
[release links](scripts/check_release_history.sh). For a push or pull request,
the [selection script](.github/ci/select.sh) identifies changed proofs,
affected programs and embedded definitions. It uses `jq` for the pure
mathematics index. A manual run, an unavailable base revision or a change
to the toolchain, shared verification scripts, workflow or scalar adapter
requests the full replay.

## Integrity, Attribution, and Licensing

Run these commands in a clean checkout with full Git history.

```sh
./scripts/check_manifest.sh
./scripts/check_release_history.sh
```

The [manifest](SHA256SUMS) covers every tracked file except itself. The
history check compares each source link with the additions in its release
and confirms that the target still exists at `HEAD`. For authenticity,
obtain the commit ID independently.

[MIT](LICENSES/MIT.txt) applies to first-party material except for ten files.
The order 2396 and 2572 proofs use [CC BY 4.0](LICENSES/CC-BY-4.0.txt)
and [Apache-2.0](LICENSES/Apache-2.0.txt), respectively.
The [Euler and Selmer proof and C99 program](certificates/euler-hasse-selmer/#licensing)
carry `LicenseRef-NatsukiYamaguchi-Academic-NC-1.0 AND CC-BY-NC-4.0`.
The Lean proofs for molecular block encoding, quantum kernels, reflected
factors, number-sector shifts, lattice phases and fermion hopping carry
`LicenseRef-NatsukiYamaguchi-Academic-NC-1.0`. Their C99 checkers use MIT.
See [LICENSE](LICENSE), [REUSE.toml](REUSE.toml) and the
[matrix credits](certificates/hadamard/#attribution). The EPFL references retain the
[upstream MIT notice](certificates/epfl/LICENSE.epfl) and [source credits](certificates/epfl/#license-and-credits).

Cite the exact revision, file, theorem and underlying data. The
[citation file](CITATION.cff) records the release authorship.

Natsuki Yamaguchi · [Copull](https://copull.ai) · [Repository](https://github.com/copull-ai/proofs)
