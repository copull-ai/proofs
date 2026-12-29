# Molecular block encoding with measurement feedback

One [ISO C99 file](c99/molecular_block_cert.c) checks seven circuits and
writes executable CUDA-Q C++, CUDA-Q Python and OpenQASM 3.0. Its scalar
router is copied verbatim from the C emitted by Lean 4.36.0 for the
[proof](proof/MolecularBlockEncoding.lean).

The circuit uses four spin orbitals to encode a dyadic model of H₂.
A particle-number shift lowers the sum of absolute Pauli coefficients
from 84 to 64 in units of $3/128$ hartree. Six Hadamards prepare the
address exactly. All six two-electron columns keep their original values, and
a dual bound shows that 64 is optimal among real Pauli expansions
agreeing on that sector.

The [theorem list](receipts/originals.json) identifies the mathematical
claims. In the `Molecular` namespace, `scalarBanks` links two machine
word reads to the selected row. `molecularColumns` gives every address
block, `molecularAction` proves the sector identity, and `dualOptimal`
proves the coefficient bound. `kraus` accounts for all outcomes with
denominators cleared. `energies` gives integer identities for the two
radical components and the other four eigenvectors. The C program
checks its circuit descriptions against exact matrices. The numerical
replays test the emitted programs and simulator behavior separately.

## Run the certificate

From the repository root, use Bash and a C99 compiler with exact-width
64-bit integers. The integer checks have no library dependencies beyond
the C standard library.

```sh
set -e
cd certificates/molecular-block-encoding
sha256sum --strict -c SHA256SUMS
d=$(mktemp -d)
cc -std=c99 -pedantic-errors -Wall -Wextra -Werror -O2 \
  c99/molecular_block_cert.c -o "$d/check"
"$d/check"
"$d/check" --report
mkdir "$d/out"
cd "$d/out"
../check --emit
```

The default run is silent. The report is one JSON line. Both commands
and the exporter run the same checks. Exit codes are 0 for success, 1
for a failed check or export and 2 for invalid arguments. Use a fresh
private output directory. The exporter checks all twelve names before
writing and rejects an existing readable output. ISO C99 has no atomic
exclusive create, so the directory must have no concurrent writers or
links to other locations.

### Replay on two simulator targets

The following commands start in the output directory above. Use
[CUDA-Q 0.17.0](https://github.com/NVIDIA/cuda-quantum/releases/tag/0.17.0)
and set `CUDAQ_INSTALL_DIR` to the SDK directory containing `set_env.sh`
and `bin/nvq++`. Each C++ build runs in a subshell so the Python process
loads its own libraries. The CPU replay used Python 3.12,
`cuda-quantum-cu12==0.17.0`, `numpy==2.5.5`, `qiskit==2.6.3` and
`qiskit-qasm3-import==0.6.0`.

```sh
(
  source "$CUDAQ_INSTALL_DIR/set_env.sh"
  nvq++ --target qpp-cpu replay.cpp -o replay
  ./replay > cpp.txt
)
python -B verify.py --cpp cpp.txt
```

For an NVIDIA accelerator with compatible CUDA libraries, use
[double precision](https://nvidia.github.io/cuda-quantum/0.17.0/using/backends/sims/svsims.html)
in both paths. This run uses only `kernels.hpp`, `kernels.py`, `replay.cpp`,
`verify.py` and `exact.txt`.

```sh
(
  source "$CUDAQ_INSTALL_DIR/set_env.sh"
  nvq++ --target nvidia --target-option fp64 replay.cpp -o replay-nvidia
  ./replay-nvidia > cpp-nvidia.txt
)
python -B verify.py --backend nvidia --cpp cpp-nvidia.txt
```

Omit `--cpp FILE` to skip the C++ data. The default CPU path imports all
seven QASM files into Qiskit. The `nvidia` path runs CUDA-Q only. The
verifier checks the selected target, precision and the native tensor
location, then prints one JSON record per comparison and a final summary
with `"status": "PASS"` on success.

## Which Hamiltonian is encoded?

The model uses H₂ at 0.735 Å in STO-3G with two spatial orbitals and
both spins. Start from the electronic coefficients in the Qiskit Nature
[Jordan–Wigner example](https://qiskit-community.github.io/qiskit-nature/tutorials/06_qubit_mappers.html#The-Jordan-Wigner-Mapping).
First add the [nuclear repulsion](https://qiskit-community.github.io/qiskit-nature/tutorials/01_electronic_structure.html#The-ElectronicEnergy-Hamiltonian)
of $0.7199689944489797$ hartree to the identity coefficient. Then round
each coefficient to the nearest multiple of $\delta=3/128$ hartree. For
example, the identity becomes $-4\delta$. The spin orbitals are
$(g\uparrow, u\uparrow, g\downarrow, u\downarrow)$ in increasing wire
order, with wire 0 at the right of a Pauli string. Here $g$ and $u$
label the bonding and antibonding orbitals.

The rest of the certificate uses integer coefficients in the energy
unit above. Each entry applies to every operator on its row.

| Pauli operators | $H$ | $H'$ |
| --- | ---: | ---: |
| $I$ | −4 | −18 |
| $Z_0, Z_2$ | 7 | 17 |
| $Z_1, Z_3$ | −10 | 0 |
| $Z_0 Z_1, Z_2 Z_3$ | 5 | −2 |
| $Z_0 Z_2, Z_0 Z_3, Z_1 Z_2, Z_1 Z_3$ | 7 | 0 |
| `XXXX`, `XXYY`, `YYXX`, `YYYY` | 2 | 2 |

Let $\hat N=\sum_i(I-Z_i)/2$. The full 16-column identity is

$$
H'=H-14(\hat N-2I)^2-20(\hat N-2I).
$$

The shift vanishes on exactly the six two-electron determinants
$3,5,6,9,10,12$. Their diagonal entries are $-22,-48,-14,-14,20,-22$.
The only couplings are $8$ in both directions between 5 and 10 and
between 6 and 9. Thus the spectrum consists of $-14\pm2\sqrt{305}$,
$-22$ three times and $-6$. The normalized vector proportional to
$4|5\rangle+(17-\sqrt{305})|10\rangle$ has energy
$(-14-2\sqrt{305})\,3/128 \simeq -1.1467616810893584$ hartree.
Determinant 5 alone gives $-48\delta=-1.125$ hartree.

The [source calculation](https://qiskit-community.github.io/qiskit-nature/tutorials/01_electronic_structure.html)
reports $-1.137306035753$ hartree. The difference of about $0.00946$
hartree comes from the coefficient discretization. All circuit errors
below are relative to the discretized model.

### Why 64 is optimal

For a real matrix, take the following functional. For a complex matrix
apply it to the real part.

$$
F(A)=(-A_{3,3}-A_{12,12}-A_{5,5}+A_{10,10})/2+A_{10,5}.
$$

On a diagonal Pauli string, complementary determinants have signs
related by the parity of the number of Z factors. Exactly one of the
two complementary pairs contributes. On a Pauli string with a nonzero
flip mask, only the last entry can contribute. Hence $|F(P)|\le 1$ for
all 256 Pauli strings. Every real Pauli expansion agreeing with $H$ on
the two-electron columns therefore satisfies $\sum_P |c_P|\ge F(H)=64$
for its coefficients $c_P$. The nine nonzero rows of $H'$ attain the bound. This reduces
the normalization by $5/21$ to $64\delta=1.5$ hartree. The bound concerns
Pauli coefficients on this encoding. It makes no claim of minimum gate
count or minimum cost over arbitrary unitary decompositions.

## Routing and feedback

The address is little-endian. The lookup takes three address bits
$(a,b,l)$ from high to low, XORs the selected bit into wire 3, and
restores wires 4 through 6 to zero. A single work bit starts at $ab$ and
visits the indicators of 11, 01, 00, 10 and 11. The forward walk loads
$(a\land b,a\lor b)$ into two banks. A controlled swap selects a bank
according to $l$. After the XOR, the inverse swap and the reverse walk
restore both banks. The eight values are `0 0 0 1 0 1 1 1`.

The unmodified `Molecular.routeWord(a,b,l,m,c,u,v)` uses seven unsigned
64-bit arguments. The first five are bits. Each of the last two is a
nine-bit row. Invalid inputs return 1024. The valid result is

$$
(1-l)u+lv+512\,(a\land b)(m\oplus c)
$$

where $m$ is a measurement and $c$ the actual decision to apply CZ.
The upper bit predicts the residual minus sign. A molecular row is
$x+16z+256s$ for $(-1)^s i^{\mathrm{popcount}(x\land z)} X^x Z^z$,
using four-bit masks. The C checker exhausts all 8,388,608 valid inputs
and probes rejection at digit and word boundaries. It checks all 64
lookup masks formed from a CZ and an X decision for each outcome and
a reverse-swap decision for each value of $l$. Exactly one mask works.

For a clean product target $t$, four T or inverse T gates write $ab$
into $t$. For a borrowed target the same network maps

$$
|a,b,t\rangle\longmapsto
i^{t(1-2ab)}|a,b,t\oplus ab\rangle .
$$

Pair this operation with its adjoint around a use that preserves
the three bits. The two phases cancel even on a superposition.
This implements the paired swaps. A standalone exact Fredkin uses a
seven-T Toffoli. A controlled parity phase uses a seven-T CCZ without
Hadamards. The exporter expands all three-wire operations into
Clifford+T gates $H,S,S^\dagger,X,Z,T,T^\dagger,CX,CZ$. There are no angle parameters.

For feedback, apply H to the recovered product and measure it. Outcome
$m$ adds $(-1)^{mab}/\sqrt 2$. If $m=1$, apply CZ to $a,b$ and X to
the measured bit. The corrected branch has the same sign as the
coherent path and a zero work bit. For $r$ such erasures each corrected
branch is $K_m=2^{-r/2}U$ on clean inputs. In particular
$\sum_m K_m^\dagger K_m=I$. Omitting CZ on outcome 1 changes the
relative phase between product values 0 and 1. Omitting the inverse
swap can leave the banks dirty, for example on address 011.

| Program | Wires | H | T or inverse T | Measurements |
| --- | ---: | ---: | ---: | ---: |
| `temporary_and` | 3 | 2 | 4 | 0 |
| `toffoli` | 3 | 2 | 7 | 0 |
| `fredkin` | 3 | 2 | 7 | 0 |
| `lookup` | 7 | 8 | 16 | 0 |
| `lookup_feedback` | 7 | 7 | 12 | 1 |
| `molecule` | 13 | 40 | 77 | 0 |
| `molecule_feedback` | 13 | 38 | 69 | 2 |

Counts are for the exported QASM before simulator optimization.
The optional terminal readout for CUDA-Q shots is separate.

## The encoded block

Wires 0–3 carry the system, 4–9 the address $j$ and 10–12 the work
bits. Let $P_j$ be the signed Pauli operator selected by the address.

| Address | $P_j$ |
| --- | --- |
| 0–15 | $-I$ |
| 16–31 | $Z_0$ |
| 32–47 | $Z_2$ |
| 48, 49, 50, 51 | $-I,-I,Z_0,Z_2$ respectively |
| 52–53, 54–55 | $-Z_0Z_1,-Z_2Z_3$ respectively |
| 56–57, 58–59, 60–61, 62–63 | `XXXX`, `XXYY`, `YYXX`, `YYYY` respectively |

Write the address from high to low as $(e,d,a,b,l,k)$. The upper pair
selects a bank. In the last bank, $(a,b,l)$ index eight rows and $k$
distinguishes the two entries of row 1. A temporary flag for $ab$ and
the two borrowed address wires route the parity phases. The first
phase uses $l$ to choose between $(1-a)b$ and $a$, the second between
$ab$ and $b$. The special row borrows system wires 0 and 2 for the
$k$ choice. Address bit $a=1$ in this bank selects a four-wire flip.
Its sign accounts for both pairs of Y factors. The two measured
products, in order, are $ab$ and $ed$. The integer checks compare
every system input and address for all four outcomes and all four CZ
control settings. Each of the twelve mismatched settings changes a sign.

For $W=H^{\otimes 6}$ the logical unitary, with work initially and
finally zero, is

$$
U=(W^\dagger\otimes I)\left(\sum_j |j\rangle\langle j|\otimes P_j\right)(W\otimes I).
$$

Its address-zero block is $\sum_j P_j/64=H'/64$. On every
two-electron input this is $H/64$. The address register is projected,
whereas all three work bits return to zero without postselection.
For example, on the vacuum the shift is 16, so equality with the
unshifted block fails there.

### Reading `exact.txt`

The file is JSON. For $w=e^{i\pi/4}$, a four-integer record
$[a,b,c,d]$ at exponent $h$ represents $(a+bw+cw^2+dw^3)/2^h$.
The three primitive matrices are row-major. The checker verifies each
prefix Gram matrix $V^\dagger V=4^h I$ for the numerator $V$.
`lookup` gives the destination of every clean input. `H` and `shifted`
are integer matrices. Each spectrum or expectation pair $[p,q]$
means $(p+q\sqrt{305})\,3/128$ hartree.

`unitary.xor_blocks` stores the entire 1024 by 1024 logical unitary
in 64 integer matrices $B_t$. The entry in row $16k+r$ and column
$16j+s$ is $B_{k\oplus j}[r,s]/64$. Here
$B_t=\sum_j(-1)^{\mathrm{popcount}(t\land j)}P_j$.
For every difference $t$ the checker verifies
$\sum_k B_k^\dagger B_{k\oplus t}=4096\, [t=0] I$.
`kraus` gives each outcome and its exact factor multiplying the
corresponding clean isometry. The first measurement is the low outcome
bit. In each representation, all additional work rows are zero.

An equivalent check keeps the full Hadamard denominators. The static
circuit has numerator $2^{34}B_t$ at exponent 40. Each measured branch
has numerator $2^{31}B_t$ at exponent 38. Their Gram matrices are
$4^{40}I$ for the static numerator and $4^{38}I$ for the sum over the
four branch numerators.

## Numerical replay and observed errors

For each of C++ and Python the replay collects 88 state columns. It
runs all eight inputs of each primitive, all 16 clean inputs of each
lookup, and all 16 system inputs with zero address for each molecular
circuit. All 8192 output amplitudes of each molecular input are checked.
The C99 integer test covers arbitrary logical address inputs as well.
The trace API supplies an additional unitary check on the three
primitives and the clean lookup columns. It numbers the first wire as
the high bit, so the verifier reverses bit order on both trace axes.
The raw state tensors have wire 0 as the low bit.

Qiskit evolves the imported instructions and projects each measurement
without rescaling, including the actual conditional bodies of both
feedback circuits. It enumerates both lookup outcomes and all four
molecular outcomes. CUDA-Q returns a collapsed state for one outcome per
state-vector call. Each language also runs 128 shots on lookup input 7
and 128 on molecular input 5. All outcomes must occur. Every shot must
have zero work bits and lie in the exact support. The comparison of
complex amplitudes uses state vectors, independently of shot counts.

The verifier reports two absolute tests for every matrix $A$ of $n$
columns. **Raw** compares unmodified entries to the exact reference,
including each QASM branch weight. For the sector and energy tests it
removes only the known molecular branch factor $1/2$ from QASM
projections. **Unit** divides the whole matrix by the single positive
number $\|A\|_F/\sqrt n$. This includes every address and work row.
The ideal Frobenius norm is 4 for a molecular state matrix and 2 for
a molecular QASM branch. The verifier prints the measured scale. No
phase adjustment, separate column scaling or relative tolerance is used.

The state-vector operations use binary64. Repeated Hadamards and T
gates accumulate roundoff. For example, the static molecular circuit
has 40 Hadamards and 77 T or inverse T gates. Raw errors, including the
deviation of the measured scale from its known value, must be below
$10^{-14}$. Unit errors must be below $10^{-15}$. These are empirical
replay thresholds. The integer identities are exact.

Here are the measured maxima, rounded up. The sector column compares
all 16 rows for each of the six two-electron inputs to $H/64$.
Ground energy is evaluated from the analytic ground projector on the
two determinants 5 and 10 using a high-precision classical contraction.
The two CUDA-Q languages gave the same maxima on each target.

| Path | Test | All entries | Sector | Ground energy (hartree) |
| --- | --- | ---: | ---: | ---: |
| CUDA-Q `qpp-cpu` | Raw | 2.887 × 10⁻¹⁵ | 2.443 × 10⁻¹⁵ | 3.730 × 10⁻¹⁵ |
| CUDA-Q `qpp-cpu` | Unit | 2.221 × 10⁻¹⁶ | 1.400 × 10⁻¹⁶ | 1.775 × 10⁻¹⁷ |
| CUDA-Q `nvidia`, Tesla T4 | Raw | 3.220 × 10⁻¹⁵ | 2.665 × 10⁻¹⁵ | 4.080 × 10⁻¹⁵ |
| CUDA-Q `nvidia`, Tesla T4 | Unit | 2.457 × 10⁻¹⁶ | 1.677 × 10⁻¹⁶ | 6.748 × 10⁻¹⁷ |
| Qiskit 2.6.3 | Raw | 5.219 × 10⁻¹⁵ | 4.885 × 10⁻¹⁵ | 7.472 × 10⁻¹⁵ |
| Qiskit 2.6.3 | Unit | 3.344 × 10⁻¹⁶ | 3.339 × 10⁻¹⁶ | 5.097 × 10⁻¹⁶ |

For the molecular feedback circuit alone on the Tesla T4, the raw
errors were at most $6.663\times10^{-16}$ for amplitudes,
$4.450\times10^{-16}$ on the sector and $6.796\times10^{-16}$ hartree
for the ground energy. The accelerator run used Python 3.13 and CUDA-Q
0.17.0. All 88 native state tensors resided on the device. Both targets
simulate quantum circuits, with no physical qubit noise model.
