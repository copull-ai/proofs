# Block encoding on a number sector

[BlockEncodingShift.lean](proof/BlockEncodingShift.lean) connects a change of Hamiltonian coefficients to the signed basis action of a reversible lookup and a sequence of Pauli products. The central equality identifies two residual **vectors**. One compares the original physical operator with the output of the word computation. The other compares the centered operator with the ideal expansion. This lets a bound proved for one residual carry over to the other.

## Number sector

Index the one-body operators $E_i$ by orbital pairs. Write $d_{pq}=\delta_{pq}$, $N=\sum_i d_i E_i$ and $X=\sum_i x_i E_i$. The operators are linear. On the input vector $v$ assume $Nv=nv$ and $NXv=XNv$. The second condition permits both orders in the product. For $b=f_1+\kappa$ the coefficient changes are

$$
\begin{aligned}
c' &= c-bn-f_2 n^2,\\
h'_i &= h_i-nx_i+bd_i,\\
g'_{ij} &= g_{ij}+x_i d_j+d_i x_j+2f_2 d_i d_j.
\end{aligned}
$$

Write $A=2cI+2\sum_i h_i E_i+\sum_{ij}g_{ij} E_i E_j$ and let $A'$ use the primed coefficients. Expanding the ordered products gives $A'v=Av$ (`sectorShiftInvariant`). The factor of two avoids division in the coefficient ring. A separate scalar offset, if retained, still acts as a scalar on the sector.

## Signed transition and uncomputation

On bits the reversible change of basis $(a,b)\mapsto(a\oplus g,b\oplus f)$ is its own inverse when $f,g$ are retained. The cross term is

$$
af\oplus bg=(a\oplus g)(b\oplus f)\oplus ab\oplus fg .
$$

Thus one mixed product suffices if the two within-group products are available. For any finite sequence of X and CNOT gates, reversing the sequence restores the input wire by wire when every control is distinct from its target. The single-gate statement `flipIff` also gives necessity. A wire controlling its own XOR loses its original value.

The function `pulse` interprets each of eight `UInt64` arguments $a,b,f,g,z,p,u,t$ as a bit by testing for a nonzero word. Here $u$ is a data bit, $p$ is the sign exponent, and $t$ is the initial work bit. With $r=65537$, `allWords` proves that the result for every such input is

$$
v+r(p\oplus zv)+r^2t,\qquad v=u\oplus t\oplus af\oplus bg .
$$

The phase uses the **output** of the flip. Internally, the fourth digit records changes to the first two controls with weights one and three. Both changes vanish. Exclusive or is evaluated as $x+y-2xy$ modulo $2^{64}$ on bit arguments. The packed digits fit in one word.

The work bit returns to its initial value. For the intended Pauli action it starts at zero. If the last product reversal is omitted on a clean input, the work bit is zero exactly when at least one of $a\oplus g,b\oplus f$ is zero. The decoder accepts only $0,1,r,r+1$. A failed work check aborts the row.

## From branches to an operator

At a given address, one leaf of a complete binary table is active. The high address loads a block and the low address routes the requested sign to the first position. Reversing the controlled swaps and the load clears the retained differences and the block. The sign feeds a finite list of rows, each acting on all data bits. `branchCorrect` identifies the decoded output, including the sign, and proves restoration of the lookup workspace. The proof covers arbitrary register sizes and includes empty lists.

Let $T_j$ be the ideal signed action of branch $j$ and $U_j$ its decoded action. The theorem `weightedCorrect` extends the branch equality to finite input superpositions and finite weighted sums. Under the sector hypotheses on the input superposition $v$, `physicalResidual` gives

$$
Av-\sum_j p_j U_jv=A'v-\sum_j p_j T_jv .
$$

An exact fit on the right yields `sectorSignal`. With an approximate fit, `errorTransfer` applies the same size function to equal vectors. No individual branch needs to preserve the number sector. Establishing a particular decomposition and its numerical error remains a separate task.

For ordered coefficients, let $w$ be a linear functional satisfying $w(y)\le B\,s(y)$ for every vector $y$, with $B\ge0$. If $|w(T_jv)|\le1$ for each branch used and $s(A'v-\sum_j p_j T_jv)\le\delta$, then `quotientLowerBound` gives

$$
\sum_j|p_j|\ \ge\ w(Av)-\delta B .
$$

This is a witness criterion. Applying it to a whole family requires testing every allowed branch. Separately, `boundedOrbitSum` counts repeated orbit images with multiplicity when their sign-aligned integer coefficients coincide and the resulting unsigned product fits in 64 bits.

## Diagonal contraction

For $m=d^T d$, $u=gd$ and $z=(d^T u)d-2mu$, the tensor $2m^2g+zd^T+dz^T$ has zero row contraction against $d$. Replacing $z$ by $z-fd$ and adding $2fdd^T$ leaves the tensor unchanged. For the subtraction convention assume $mx_0=u$ and $d^T x_0=2mk$. Putting $x=x_0-kd$ gives $(g-xd^T-dx^T)d=0$.

## Reproduction

The [C99 checker](c99/block_shift_cert.c) exercises all 256 bit classes with four choices of representative words. It tests affine reversals, integer contractions for sizes 1 through 54, and lookup in full and padded tables with up to five high and five low address bits.

For a four-mode example, it independently forms the columns of $A'$ for $n=0,\ldots,4$. A Walsh transform expands $16A'$ in the 256 signed permutations $Z^zX^d$. The checker reconstructs each column by looking up signs and running two rows per term. On the sector it compares against $16A$ and tests the residual and the bound from the dual problem after removing a smallest nonzero term. It also checks that the shift changes at least one entry outside the selected sector.

Use Lean 4.36.0 and an ISO C99 compiler. From this directory run

```sh
work=$(mktemp -d)
LEAN_NUM_THREADS=1 lean --root=proof -c "$work/BlockEncodingShift.c" proof/BlockEncodingShift.lean
cc -std=c99 -O2 -Wall -Wextra -Werror -pedantic-errors \
  ../../scripts/slice_verbatim.c -o "$work/slice"
"$work/slice" c99/block_shift_cert.c "$work/BlockEncodingShift.c"
bash ../../scripts/test_bounds.sh block-encoding
sha256sum --check SHA256SUMS
```

[Declaration record](receipts/originals.json) · [Lean license](../../LICENSES/LicenseRef-NatsukiYamaguchi-Academic-NC-1.0.txt) · [MIT for C99 and documentation](../../LICENSES/MIT.txt)

Natsuki Yamaguchi · [Copull](https://copull.ai) · [Proofs](https://github.com/copull-ai/proofs)
