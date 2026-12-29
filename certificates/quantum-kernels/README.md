# Exact quantum kernels over the eighth roots of unity

The [Lean proof](proof/QuantumKernels.lean) connects a four-word input to
matrix entries, circuit evolution, signed Pauli transport and measurement
feedback. The [ISO C99 checker](c99/quantum_kernels_cert.c) contains the
unmodified scalar function emitted by Lean 4.36.0. It checks the bundled
programs with integer arithmetic and exports the same instructions to
CUDA-Q and OpenQASM 3.0.

## Reproduce the checks

Run the following from the repository root in Bash. Only a C99 compiler
with exact-width 64-bit integer types is needed for the built-in tests.

```sh
(
  set -e
  cd certificates/quantum-kernels
  sha256sum --strict -c SHA256SUMS
  d=$(mktemp -d)
  cc -std=c99 -pedantic-errors -Wall -Wextra -Werror -O2 c99/quantum_kernels_cert.c -o "$d/check"
  "$d/check"
  "$d/check" --report
)
```

A successful default run is silent. The report counts 23 static circuits,
97 nonempty prefixes, 90 basis columns, 452 matrix entries, 15 Clifford
circuits and 432 Pauli rows. It also checks two measurement branches and
rejects three incomplete feedback masks. Exit codes are 0 for success, 1
for a failed check or export and 2 for invalid arguments.

### Replay on CUDA-Q and Qiskit

Use an active Python 3.12 environment with `cuda-quantum-cu12==0.17.0`,
`qiskit==2.6.3`, `qiskit-qasm3-import==0.6.0` and `numpy==2.5.5`.
For C++ set `CUDAQ_INSTALL_DIR` to the CUDA-Q 0.17.0 SDK directory
containing `set_env.sh` and `bin/nvq++`. The SDK environment is confined
to the C++ step. The Python process loads its own runtime libraries.

```sh
(
  set -e
  d=$(mktemp -d)
  printf 'Replay directory %s\n' "$d"
  cc -std=c99 -pedantic-errors -O2 certificates/quantum-kernels/c99/quantum_kernels_cert.c -o "$d/check"
  mkdir "$d/out"
  cd "$d/out"
  ../check --emit
  (
    source "$CUDAQ_INSTALL_DIR/set_env.sh"
    nvq++ --target qpp-cpu replay.cpp -o replay
    ./replay > cpp.txt
  )
  env -u LD_LIBRARY_PATH python -B verify.py --cpp cpp.txt
)
```

For a Python-only replay, run `python -B verify.py` immediately after
`../check --emit` and omit the remaining commands inside the outer block.
Use a fresh private output directory on each run. The exporter refuses
readable files with the same names. It writes 24 QASM files, `kernels.py`,
`kernels.hpp`, `replay.cpp`, `verify.py` and `exact.txt`. The drivers and
kernels are generated locally. A complete run ends with `"status": "PASS"`.

The static comparison uses every computational basis input. It measures
the maximum complex absolute difference against the exact coefficients
and between each pair of runtime paths. The bound is $10^{-15}$ with no
phase adjustment or relative tolerance. Shape mismatches and nonfinite
values fail. The following maxima were observed with the versions above
and the double-precision `qpp-cpu` simulator.

| Comparison | Maximum absolute error |
| --- | ---: |
| CUDA-Q Python unitary and basis states | 3.272 × 10⁻¹⁶ |
| CUDA-Q C++ unitary and basis states | 3.272 × 10⁻¹⁶ |
| Qiskit operator and basis states | 4.441 × 10⁻¹⁶ |
| All pairs of static runtime paths | 4.003 × 10⁻¹⁶ |
| Qiskit projections with conditional feedback | 6.662 × 10⁻¹⁶ |

Here the numbers are rounded up. Qubit 0 is the least significant bit.
CUDA-Q unitary traces are bit-reversed on both axes. C++ state indexing
needs the output rows reversed in bit order. An empty trace can be a
scalar, expanded to the identity only for the empty program. The four
basis states of that program are also simulated directly.

## What is proved

Let $w=e^{i\pi/4}$, so $w^4=-1$ and $\sqrt 2=w-w^3$. Each matrix entry
has the form $(a+bw+cw^2+dw^3)/2^h$ for four integers and the shared
Hadamard count $h$. Multiplication by $w$ sends $(a,b,c,d)$ to
$(-d,a,b,c)$. Conjugation sends it to $(a,-d,-c,-b)$. The exact proof
uses the Horner product $ay+w(by+w(cy+wdy))$. For the numerator matrix
$V$, the column law is $V^\dagger V=4^h I$. This gives the identity Gram
matrix after division by the common denominator.

The eight [roots](receipts/originals.json) are in namespace `Eighth`.

| Root | Statement |
| --- | --- |
| `M1` | Rotation, adjoint, Hadamard and tensor identities for abstract additive groups and a compatible pairing. |
| `M2` | Necessary and sufficient conditions for phase correction and reset, including the relative sign lost without correction. |
| `M3` | Composition at any cut on two or three wires, and transport of ordered Pauli products and stabilizers on two wires. In particular $HYH=-Y$. |
| `M4` | Exact conjugate products, column inner products, the two-wire reverse program and three-wire routing. |
| `M5` | The word expression by definitional equality, bounded digit recovery and its correspondence with local matrix action. |
| `M6` | Validity, rejection and decoded evolution for all finite streams of word pairs, including the empty stream. |
| `M7` | Conservation on accepted streams using `M4` and `M6`, simultaneous rejection on invalid input, continuation, reversal and feedback. |
| `clean_and` | The explicit 15-gate AND network and both corrected branches on arbitrary data amplitudes with a clean work qubit. |

The scalar function takes an opcode, control, target row and target column.
Opcodes 0 through 9 are $H,S,S^\dagger,X,Y,Z,T,T^\dagger,CX,CZ$.
Each bit input tests zero versus nonzero. The output encodes the four
numerator coefficients in base 65536, low degree first, with bias 1 in
each digit. An invalid opcode returns `0x0003000000000000`. Unsigned
operations are modulo $2^{64}$. The C99 matrix checker limits programs
to three wires and 12 Hadamards. Each lane is bounded by $4^{12}=2^{24}$
and a Gram accumulation by $8\cdot4\cdot 2^{48}=2^{53}$. The finite
test suite and these implementation bounds are separate from the Lean
statements for arbitrary finite lists.

## Measurement and cleanup

For data bits $a,b$, the network writes $ab$ into qubit 2. A Hadamard
and a measurement give outcome $m$ and the factor $(-1)^{mab}/\sqrt{2}$.
When $m=1$, a controlled Z on the data cancels the sign and X resets
the work qubit. For each outcome the unnormalized map is

$$
K_m x = (x,0)/\sqrt{2},\qquad
K_0^\dagger K_0+K_1^\dagger K_1=I.
$$

The records remain distinct. The exported test surrounds the network
with Hadamards on each data qubit to expose a relative phase error.
Qiskit imports the conditional from `cleanup.qasm`. The driver projects
each of four input columns and evolves the actual conditional block to
compare both $8\times4$ maps. It also samples the measurement with
`Statevector.measure`. CUDA-Q executes the dynamic kernels with `run` in
Python and C++. Each of the three 128-shot tests must see both outcomes,
with all three output qubits zero after the final data Hadamards. These
shots check execution of feedback. The branch identities come from the
exact calculation.

The proof covers the word kernel and mathematical operations. The
surrounding C99 checks, exporters, compilers and external simulators
are tested separately. The [scope](proof/scope.json) binds the original
source to its SHA-256 digest.

Copyright 2026 [Natsuki Yamaguchi](https://copull.ai) ·
[Proof repository](https://github.com/copull-ai/proofs)
