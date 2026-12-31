# Exact quantum kernels over the eighth roots of unity

The [Lean proof](proof/QuantumKernels.lean) connects a four-word input to
matrix entries, circuit evolution, signed Pauli transport and measurement
feedback. The [ISO C99 checker](c99/quantum_kernels_cert.c) contains the
unmodified scalar function emitted by Lean 4.36.0. It checks the bundled
programs with integer arithmetic and exports the same instructions to
OpenQASM 3.0.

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

### Export the circuits

After compiling the checker above, run these commands inside the same
subshell, before its closing parenthesis.

```sh
mkdir "$d/out"
(cd "$d/out" && ../check --emit)
```

The exporter writes 24 OpenQASM files and `exact.txt`, a JSON record of
the integer reference data. Use a fresh private directory without other
writers or links. The checker refuses to overwrite a readable output.
For a release-wide replay and checks on the exported files, use
[the quantum test script](../../scripts/test_quantum.sh) from the root.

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
The file `cleanup.qasm` describes this feedback circuit. The exact branch
identities account for both outcomes without sampling. Execution on a
particular device or simulator is a separate experiment.

The proof covers the word kernel and mathematical operations. The
surrounding C99 checks, exporter and compiler are separate parts of
the replay. The [scope](proof/scope.json) binds the source to its SHA-256
digest.

Copyright 2026 [Natsuki Yamaguchi](https://copull.ai) ·
[Proof repository](https://github.com/copull-ai/proofs)
