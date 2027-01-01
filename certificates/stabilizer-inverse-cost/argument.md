# The cost of the inverse first map

Write $b=2P$, $n=2^P$, $l=2^Q$ and $m=|G|$. In the bases of S41561
the target of S43146 is
$$
 M=\sum_{i,j=1}^n\sum_{k=1}^l |ij\rangle\,|ik\rangle\,|jk\rangle .
$$
Order the first register so that the $i$ bits precede the $j$ bits.
The source is a sum of $m$ terms $v_g\otimes |g\rangle\otimes |g\rangle$.
All we use about $v_g=P_g|T\rangle^{\otimes b}$ is that it is a
product across the $b$ qubits. Put $\mu=m/(n^2l)$. The size bound
in S43146 gives $\mu\le 2^{-27P/32}$.

For any one restriction let $F$ be the first map and $Y$ the resulting
tensor. The $A$ flattening of $M$ has orthogonal rows of norm $\sqrt l$,
so in any sequence $Y\to M$, eventually $F$ is invertible. Work where
it is invertible and write
$$
 X=F^{-1}/\|F^{-1}\|_F,\qquad
 e=\|(X\otimes I\otimes I)(Y-M)\|_F/\sqrt l .
$$
Here and throughout $\|\cdot\|_F$ is the Euclidean norm of all entries.
In particular $e\le\|Y-M\|_F/\sqrt l$. This tends to zero with no
condition number hypothesis.

## A test for every Clifford

For a map $D$ from the $ij$ register to $b$ qubits set
$$
             J(D)=(D\otimes I\otimes I)M/\sqrt l .
$$
This is an isometry for the Hilbert-Schmidt inner product, since
the pairs $(ik,jk)$ in the sum for $M$ are all distinct. Form a matrix
by putting the $B$ register and a set $S$ of the output qubits of $D$
on the row side, and $C$ and the remaining qubits on the column side.
We will use sets $S$ of size $P$, so both sides have dimension $n^2l$.

For a Clifford unitary $D$ there is such an $S$ making this matrix of
$J(D)$ a unitary divided by $\sqrt l$. The following short proof
includes the coordinate choice. The underlying stabilizer pivot
principle and mixed flattenings also occur in the prior work in
[PR 240](https://github.com/unitaryfoundation/stabrank-research/pull/240).

Represent Paulis modulo phases by two bits per qubit. Their
commutation form has matrix $\Omega$ with one off-diagonal exchange
block per site. Form a $2P$ by $4P$ binary matrix $H$ whose rows
label the conjugates under $D$ of the $X,Z$ generators on the $i$
register. As conjugation preserves commutation, $H\Omega H^t$ is
nonsingular.

Apply Cauchy-Binet over the binary field. For a $2P$-set $I$ of
columns write $H_I$ for its minor matrix and $\bar I$ for the image
of $I$ under simultaneous exchange of the two bits at each site.
Then
$$
      1=\det(H\Omega H^t)=\sum_I\det(H_I)\det(H_{\bar I}).
$$
Nonfixed sets cancel in pairs. A fixed set consists of both bits on
each of $P$ sites, so for some such set the projection to those sites
is injective on the row space. Take $S$ to be the complementary sites.

Drop the $k$ wire temporarily. In the unit vector
$n^{-1}\sum_{ij}D|ij\rangle\,|i\rangle\,|j\rangle$ every nonidentity
Pauli supported on $S$ and the $i$ reference has zero expectation.
Indeed, for $R$ on $S$ and $H_0$ on $i$ this expectation is
$$
 n^{-2}\operatorname{tr}\big(D^* R D (H_0^t\otimes I)\big),
$$
with identity factors on unused qubits understood. A nonzero trace
forces $R$ to have the label of the conjugate of $H_0^t\otimes I$.
This is a row combination projecting to zero on the chosen sites,
so both labels must vanish. The Pauli basis now gives a maximally
mixed reduced state on the row side. Restoring the normalized
$k$ wire proves the claimed matrix identity for $J(D)$, whose
Frobenius norm is $n$.

This also works for
$$
       W=U D (V_1\otimes V_2),                            \tag{1}
$$
where $U$ is a product of one-qubit unitaries and $V_1,V_2$ are
arbitrary unitaries of size $n$. The right factors act by transposes
on the two reference registers. All these operations are local
to the chosen sides.

## The inverse at finite error

The matrix of $Z=(X\otimes I\otimes I)Y/\sqrt l$ has rank at most $m$
for **every** $S$. Indeed $XF$ is scalar, so each surviving column
$v_g$ is a product vector on the original qubits. The last two
maps are arbitrary. Also $\|Z-J(X)\|_F=e$.

Choose the set $S$ for the test $W$ and let $E$ be the orthogonal
projector onto the column space of this matrix of $Z$. Since $J(W)/n$
has all singular values equal to $1/(n\sqrt l)$,
$$
      \|E J(W)/n\|_F^2\le m/(n^2l)=\mu.
$$
Since $(I-E)Z=0$, we have $\|(I-E)J(X)\|_F\le e$. Split the inner
product along $E$ and its complement and use Cauchy-Schwarz, with
both $J(X)$ and $J(W)/n$ of norm one. This proves
$$
            |\operatorname{tr}(W^* X)|/n\le\sqrt\mu+e.   \tag{2}
$$
The estimate is uniform over (1). In particular it holds at $e=0$
for every accumulation point of the normalized inverses in a
degeneration, including singular accumulation points.

## Sparse inverses and arbitrary Pauli filters

Fix $U,V_1,V_2,D$ as in (1). Replace $D$ by $R D$ as $R$ runs over
the standard phase-free tensor products of the four Pauli matrices. The resulting matrices divided by $n$ are an
orthonormal basis. By (2), squared projection onto any $r$ basis
elements is at most $r(\sqrt\mu+e)^2$. Therefore approximation of
$X$ by a sum of $r$ such elements with squared error at most
$\eta<1$ requires
$$
                  1-\eta\le r(\sqrt\mu+e)^2.              \tag{3}
$$
This holds even when the choice of basis varies with the restriction.

Suppose, up to scalar and the two outside unitary factors,
$F^{-1}$ is a product of Cliffords and at most $t$ invertible filters
$aI+bR$ with $R$ a Hermitian Pauli string. Move all Cliffords to the
right by conjugation and expand. The Pauli labels now lie in the
binary span of the at most $t$ conjugated filter labels. Thus if
that span has dimension $d$, the expansion uses at most $2^d$
elements of one basis. On a convergent sequence to $M$, a uniform
upper bound $d_0$ on $d$ consequently satisfies
$$
                 2^{d_0}\mu\ge1,\qquad
                 t\ge d_0\ge 27P/32                      \tag{4}
$$
when $d_0$ is taken as the maximum along the sequence, omitting
any initial noninvertible terms, and the size bound holds. The
filter coefficients may vary without bound. Inverting a filter
gives another of this form, since $R^2=I$ (a scalar filter is
immediate).

## Compressing a Clifford circuit

For a circuit unitary on the data and any number of extra qubits,
let its zero block mean the map on the data obtained by initializing
and projecting every extra qubit to $|0\rangle$. We need that the
zero block of a Clifford is a linear combination of data Cliffords
with sum of absolute coefficients at most one.

It suffices by iteration to compress one qubit at a time. Denote its
$Z$ by $Z_a$, the Clifford by $C$ and $B=C Z_a C^*$. A Clifford
preserving the zero sector induces a Clifford there. Indeed conjugate
a data Pauli by that Clifford. The result is a Pauli preserving the
sector, hence restricts to a data Pauli there.

* If $B=Z_a$, use this observation. If $B=-Z_a$, the block is zero.
* If $B$ anticommutes with $Z_a$, set $L=(I+Z_a B)/\sqrt2$. This is
  a Clifford since $Z_a B$ is an anti-Hermitian Pauli squaring to
  $-I$, and conjugation by $L$ fixes commuting Paulis and multiplies
  anticommuting ones by $Z_a B$. Also $L B L^*=Z_a$. On the image of
  the input zero sector, $L$ acts as $(I+Z_a)/\sqrt2$. Thus the block
  of $C$ is $1/\sqrt2$ times the induced Clifford of $LC$.
* Otherwise $B$ commutes with $Z_a$ and is independent of it. There
  is a Clifford $L$ taking $B$ to $Z_a$ and fixing the simultaneous
  positive eigenspace pointwise. To see this, conjugate on the data
  to write $B$ as $Z_1$ or $Z_1 Z_a$. Single-qubit Cliffords turn the
  nontrivial factors into $Z$'s, controlled additions reduce a product
  to one factor, and an $X$ corrects a sign. In these coordinates use
  a swap of sites $1,a$ in the first case, or a controlled addition
  from $1$ to $a$ in the second, then undo the coordinate change.
  Now $C^*Z_a C$ commutes with $Z_a$ and induces a Hermitian data
  Pauli $R$ in the input zero sector. On its positive eigenspace
  the output of $C$ lies in the simultaneous positive eigenspace,
  so it agrees with $LC$. On the negative eigenspace the block of
  $C$ vanishes. The block is therefore the induced Clifford of $LC$
  times $(I+R)/2$, as claimed.

Set $\lambda=4-2\sqrt2$. For the gate $T=\operatorname{diag}(1,e^{i\pi/4})$
and $S=T^2$ one has
$$
     T=\frac{e^{i\pi/8} I+e^{-i\pi/8} S}{2\cos(\pi/8)}.
$$
The sum of absolute coefficients is $\sqrt\lambda$, also for the
adjoint expansion. Expanding $t$ such gates and compressing each
Clifford term proves that any zero block $K$ of this circuit has a
Clifford expansion of total absolute weight at most $\lambda^{t/2}$.
This bound applies to the actual block before any rescaling.

## Gate cost, approximation and success

For $W=U K(V_1\otimes V_2)$ with the outside factors as in (1),
linearity and (2) give
$$
     |\operatorname{tr}(W^* X)|^2/n^2
          \le \lambda^t(\sqrt\mu+e)^2 .                  \tag{5}
$$
In particular this bounds the squared overlap with every unitary
implemented with clean extra qubits. If $F$ is proportional to
$W^*$, write $F=\alpha W^*$. Then $|\operatorname{tr}(W^* X)|=
n^2/(|\alpha|\,\|F^{-1}\|_F)=n^2/\|K^{-1}\|_F$. The left side of
(5) is the harmonic mean of the squared singular values of $K$.
It is at least the least squared singular value, the minimum
success probability over unit data inputs.

Suppose all sufficiently close restrictions in a sequence $Y\to M$
have $F$ of the preceding form with $t$ an upper bound on the gate
counts and minimum block success at least $p$. Passing to the limit,
$$
                     p\le\lambda^t\mu.
$$
For unitary blocks $p=1$. At the size in S43146 this forces
$$
          t\ge\frac{27P}{32\log_2\lambda}>\frac{945P}{256}. \tag{6}
$$
This is also necessary if the normalized inverses are approached in
Frobenius norm by $W/n$ with unitary blocks and the same gate bound,
by (5). Neither the extra-qubit count nor the unitaries need be fixed.

Here is an integer check of the strict inequality in (6).
Since $7071^2<2\cdot5000^2$, $\lambda<11716/10000$. In the table
each entry divided by 10000 upper bounds the indicated power of
$\lambda$.
$$
\begin{array}{c|rrrrrrrr}
 k&1&2&4&8&16&32&34&35\\ \hline
 u_k&11716&13727&18844&35510&126097&1590046&2182657&2557201
\end{array}
$$
Check $u_j u_k\le10000u_{j+k}$ for the five doublings, then for
$32+2$ and $34+1$. The last entry is less than $256\cdot10000$,
so $\lambda^{35}<2^8$. This proves (6).

The result does not exclude arbitrary complex first maps. In
particular, making a zero block proportional to an invertible map
at very small success probability need not violate (5).
