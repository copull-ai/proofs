# Lattice phases

[The Lean proof](proof/LatticeCohomology.lean) connects a closed-walk identity to a reversible implementation of diagonal spin phases. Its main theorem, `phaseCongruence`, covers any finite list of squares and pairs of squares sharing one edge. The implementation threads one work bit through the list. Every input spin is restored, the work bit returns to zero, and the amplitude acquires the phase of the total edge energy.

## Closed walks and sharpness

Write $Z(b)=(-1)^b$ and label an edge by the exclusive or of its endpoint spins. Along any walk the labels telescope to the difference of the endpoint spins. Conversely, for a table of labels on all ordered pairs of vertices, vanishing parity on every closed walk from a fixed vertex $o$ is sufficient. The labels from $o$ give a spin assignment. The proof of `potentialIff` only needs the return walks through one or two intermediate vertices for this direction.

For successive edge bits $x,y,w,\ell$, write $g=[x=y=w]$. The identity

$$
Z(x)+Z(y)+Z(w)+Z(\ell)=2Z(x)-2Z(x\oplus g)
$$

holds **if and only if** $x\oplus y\oplus w\oplus\ell=0$ (`collapseIff`). On a square with cyclic vertices $a,b,c,d$, the marker $g$ is $[a=c][b=d]$. The three integer energies $-4,0,4$ all occur. Thus two binary signs suffice, while no one-bit selector followed by any integer-valued readout can give all the exact energies (`oneBitImpossible`). This bound concerns integer readout before identifying phases modulo a period.

Two squares with the same first edge have seven edges counted with that edge included once. Their combined exponent is

$$
3Z(x)-2Z(x\oplus g_L)-2Z(x\oplus g_R).
$$

## From the word to the phase

`plaquetteWord` accepts the binary address $16a+8b+4c+2d+s$ for a work bit $s$. Its arithmetic takes place modulo $2^{64}$. On bits, $p+q-2pq$ represents exclusive or exactly. The word computes $x=a\oplus b$, temporarily marks $s\oplus g$, records $y'=x\oplus s\oplus g$, then reverses the marking and basis changes. The seven output digits in increasing powers of 17 are

$$
(d,c,b,a,y',x,s).
$$

`machineBranch` proves the word equation by reduction on all 32 branches. `totalWord` covers every `UInt64` input. All addresses at least 32 return the same rejection value $2^{25}$, above every valid output. The mathematical decoder compares the remaining value to successive powers of 17. The [C99 checker](c99/lattice_cohomology_cert.c) extracts digits by Euclidean division.

With a clean input, omitting the final marker reversal leaves work equal to one precisely when both diagonals have equal endpoint spins (`missingResetIff`). For the complete transition, the exponent $2Z(x)-2Z(y')$ agrees with the square energy exactly when the returned work bit is zero (`exactIffClean`).

For any action $T$ of integer exponents satisfying $T_0(v)=v$ and $T_j(T_i(v))=T_{i+j}(v)$, `tileExact` composes the two or three rotations read from the word with a clean initial work bit. The shared edge and restored work bit feed the second face. `phaseCongruence` then proves the result by induction, including the empty list. Taking $T_k(v)=e^{-i\theta k}v$ gives the ideal diagonal action on each computational basis branch. The theorem concerns exact phases. Separate estimates are needed for product formulas and finite gate synthesis.

## Additional identities

- `plaquetteMajority` expresses the same square energy using the fourth edge and the majority of the first three.
- `fiveBits`, `singletReadout` and `counterRestore` verify the parity and majority counters, Bell-coordinate singlet selection and restoration of both work lines.
- `pauliAdjointCubeDegeneracy` proves $D^3(B)=16D(B)$ entrywise for $D(M)=AM-MA$, $A=X_0+X_1$ and $B=Z_0 Z_1$.

## Reproduction

Use Lean 4.36.0 and an ISO C99 compiler. From this directory run

```sh
work=$(mktemp -d)
lean --root=proof -j1 -D Elab.async=false -c "$work/LatticeCohomology.c" proof/LatticeCohomology.lean
cc -std=c99 -O2 -Wall -Wextra -Werror -pedantic-errors ../../scripts/slice_verbatim.c -o "$work/lattice_slice"
"$work/lattice_slice" c99/lattice_cohomology_cert.c "$work/LatticeCohomology.c"
cc -std=c99 -O2 -Wall -Wextra -Werror -pedantic-errors c99/lattice_cohomology_cert.c -o "$work/lattice_cert"
"$work/lattice_cert"
sha256sum --check SHA256SUMS
```

The checker exits silently with status zero on success. It enumerates all 512 three-vertex label tables, 16 independent edge patterns, 32 spin and work settings, 64 shared-edge configurations, 32 five-bit inputs and 256 Bell-pair and work settings. It also checks rejected addresses 32 through 511 and the largest word, and computes the matrix commutators independently.

[Declaration record](receipts/originals.json) · [Lean license](../../LICENSES/LicenseRef-NatsukiYamaguchi-Academic-NC-1.0.txt) · [MIT for C99 and documentation](../../LICENSES/MIT.txt)

Natsuki Yamaguchi · [Copull](https://copull.ai) · [Proofs](https://github.com/copull-ai/proofs)
