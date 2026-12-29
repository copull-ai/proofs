# Fermion hopping

For any finite sequence of signed quarter turns on one bond,
[`Hopping.hoppingEvolution`](proof/FermionHopping.lean) identifies every
matrix entry with the result of a packed-word computation. It also proves
conservation of the particle count and return of the work bit to zero.
[The declaration record](receipts/originals.json) lists the entry points.

## Two-site generator

Order the basis as $|00\rangle,|01\rangle,|10\rangle,|11\rangle$.
Write $C=\mathrm{CNOT}_{0\to1}$ and $W=(I\otimes X)C(\sqrt{2}H\otimes I)C$,
where $H$ is the Hadamard matrix. With $Y|a\rangle=i(-1)^a|1-a\rangle$,
`columnNorm` and `cliffordHoppingSum` give the Gaussian integer identities

$$
W^\dagger W=2I,\qquad
W^\dagger(Z_0+Z_1)W=2(X_0X_1+Y_0Y_1).
$$

A pulse has a turn $t=l+2h$ and a parity bit $r$. Put $s=(-1)^r t$ and
$D_s=\operatorname{diag}(i^s,1,1,i^{-s})$. The parity is an input to the
local calculation. For adjacent sites it is zero. If intervening occupation
bits contribute a sign, the caller supplies their parity.

## Word and matrix agreement

`hopWord` takes seven bit-valued `UInt64` arguments in the order
$a,b,r,l,h,w,u$. It computes the flag $w\oplus a\oplus b$, uses it to
control the exchange and the phase, and optionally uncomputes it when
$u=1$. The five base-17 digits, least significant first, are the two
output occupations, the low and high bits of the exponent of $i$, and
the final work bit. The bit polynomial $x+y-2xy$ is evaluated modulo
$2^{64}$. The packed result lies between 0 and 88,741.
`packedStep` and `readPack` prove the encoding and its exact recovery.

`workIff` proves that the work bit equals its input **if and only if**
$u=1$ or $a=b$. In particular, omitting uncomputation on $|01\rangle$
leaves an initially clean work bit set. With $w=0$ and $u=1$, equal
occupations are unchanged. Unequal occupations are exchanged for odd $t$
and acquire the factor $i^s$ for every $t$.

For a pulse list $P$, `run` passes each returned work bit into the next
step. Let $y_P(x)$ and $e_P(x)$ be its final occupations and accumulated
phase exponent starting at $x$ with clean work. For every $x,y$,

$$
\left[W^\dagger\left(\prod_{p\in P}D_{s_p}\right)W\right]_{y,x}
=2\,\mathbf{1}_{y=y_P(x)}\,i^{e_P(x)}.
$$

The proof multiplies the diagonal characters and separately composes
the decoded transitions by induction on $P$. The theorem applies to
every prefix, including the empty list. `roundTrip` proves exact
restoration of occupations, phase and clean work after negating the
angles. All pulses here have the same eigenbasis.

## Equal-weight sums

Write $Z(b)=(-1)^b$. For three disjoint bonds let $l,m,h$ be the bits
of the population of the six diagonal bits, least significant first.
`threeBondHoppingAdder` gives their sum of signs as

$$
Z(l)+2Z(m)+4Z(h)-1.
$$

For three occupation pairs $(a_j,b_j)$ let $p,q$ encode the population
of their three ANDs in the same order. `onsiteHubbardThreePair` gives

$$
\sum_{j=1}^3 \bigl(Z(a_j)Z(b_j)-Z(a_j)-Z(b_j)+1\bigr)
= 6-2Z(p)-4Z(q).
$$

Both scalar offsets are retained. The results concern the stated local
operators. They give no synthesis cost or approximation guarantee for a
many-body evolution.

## Local checks

The [C99 checker](c99/fermion_hopping_cert.c) contains one verbatim
Lean-generated function. It checks all 128 bit inputs, both orthogonality
products, the generator, all 64 inputs to each equal-weight identity, and
all 4,681 lists of lengths zero through four on all four columns.
It takes no input and exits silently with status zero on success.

Run these commands from this directory with Lean 4.36.0.

```sh
work=$(mktemp -d)
lean --root=proof -c "$work/FermionHopping.c" proof/FermionHopping.lean
cc -std=c99 -O2 -Wall -Wextra -Werror -pedantic-errors \
  ../../scripts/slice_verbatim.c -o "$work/slice"
"$work/slice" c99/fermion_hopping_cert.c "$work/FermionHopping.c"
bash ../../scripts/test_bounds.sh fermion-hopping
sha256sum --check SHA256SUMS
```

[Lean license](../../LICENSES/LicenseRef-NatsukiYamaguchi-Academic-NC-1.0.txt) · [MIT for C99 and documentation](../../LICENSES/MIT.txt)

Natsuki Yamaguchi · [Copull](https://copull.ai) · [Proofs](https://github.com/copull-ai/proofs)
