# The phase at the common origin

Let $f$ be a unit vector on $n\ge1$ qubits in the span of four unit
stabilizer states $s_0,\ldots,s_3$. Shorter lists can repeat a state.
Write $\psi=\Psi_2(f)$ in the convention of S41400. We prove
$$
                      \psi>4^{-5}=1/1024.
$$
This is a norm-based argument. No bound on a coefficient of a
stabilizer decomposition is assumed.

## Two tools

The exponent of a stabilizer code $C$ is $\log_2\dim C$. Write
$E_C$ for its projector and $p_C=\|E_C f\|^2$. The hull of a set of
codes is the smallest stabilizer code containing them. By S3780
its signed group is the intersection of their signed groups, so
taking hulls in stages gives the same answer.

For codes $C,D$ of exponents $a,b$ with hull exponent $H$ we have
$$
 \|E_C E_D\|^2 \ \le\ \operatorname{tr}(E_C E_D)
 \ \le\ 2^{a+b-H}.                                      \tag{1}
$$
The first inequality compares the operator and Hilbert-Schmidt
norms of $E_C E_D$. For the second, average each signed group to get
the projector. In the trace of the product only equal Pauli labels
contribute. Terms with matching signs give
$2^n 2^{n-H}/(2^{n-a}2^{n-b})$. Opposite signs subtract. In fact
if any shared label has opposite signs, the two codes are orthogonal,
as they lie in different eigenspaces of one Hermitian Pauli. Thus
for lines with nonzero overlap the squared modulus is exactly
$2^{-H}$. For a pair of lines write $d$ for this $H$ when the
overlap is nonzero and set $d=\infty$ when it vanishes.

If $f$ lies in the sum of $m$ codes and all pairwise projector
products have operator norm at most $r$, then
$$
              \sum_C p_C \ \ge\ 1-(m-1)r.                \tag{2}
$$
Write $f=\sum_C v_C$ with $v_C\in C$ and let $c=\sum_C\|v_C\|^2$.
Bounding the cross terms by $r\|v_C\|\|v_D\|$ and using twice the
product at most the sum of squares gives $1\ge(1-(m-1)r)c$.
Cauchy-Schwarz on $1=\sum_C\langle E_C f,v_C\rangle$ gives
$1\le c\sum_C p_C$, proving (2).

## Small hulls

Suppose for contradiction that $\psi\le1/1024$. Keeping one syndrome
in S41400(3) and applying its dimension bound to the normalized
projection gives $2p_C^4\le(2^a+1)\psi$. This is automatic for a
zero projection. In particular the following upper bounds are strict.
Each follows by raising the bound to the fourth power.
$$
\begin{array}{c|rrrr}
 a\text{ at most}&0&3&4&7\\ \hline
 p_C\text{ below}&18/100&26/100&31/100&51/100
\end{array}
$$
The full hull has exponent $N\ge11$, since otherwise
$\psi\ge 2/1025$.

* If a triple has hull exponent at most seven, use its hull and the
  remaining line. By (1) their overlap is at most $1/4$. The sum of
  the two probabilities is at least $3/4$ by (2), yet below $69/100$.
* If two disjoint pairs both have hull exponent at most four, use the
  two pair hulls. By (1) the squared overlap is at most $1/8$.
  Take $r=36/100$ in (2). The sum is at least $64/100$ and below
  $62/100$.
* Now every triple has hull exponent at least eight. If some pair
  has hull exponent at most three, take its hull and the two other
  lines. The products between the hull and either line have squared
  norm at most $2^{3-8}$ by (1). The other two lines have hull
  exponent at least five by the preceding case. Thus $r=18/100$
  suffices for all three products. Again (2) gives at least $64/100$
  and the table gives less than $62/100$.

Consequently $d\ge4$ for every edge. No two disjoint edges have
$d=4$, and every triple has hull exponent at least eight.

## A bound that keeps the phase

Choose a center and apply a common Clifford taking it to $|0^n\rangle$.
For neighbors $i,j$ having nonzero overlaps with that center, write
$d_i,d_j$ for the two incident values of $d$. Rephase the neighbors
to have positive coefficients $x_i=2^{-d_i/2},x_j=2^{-d_j/2}$ at the
origin. By the affine-support description of S0001, their supports
are binary linear spaces $U_i,U_j$ of dimensions $d_i,d_j$, with
constant modulus on each.

For completeness, for one such neighbor let $U$ be the image of
its stabilizer labels under projection to the $X$ part. Translation by
any element of $U$ preserves the modulus. The kernel consists of
positive $Z$ strings since the origin is in the support. Commutation
and dimension show that their labels run through $U^\perp$. They
force the support into $U$, and translation from zero fills it.
Normalization identifies its dimension with $d_i$ or $d_j$.

The signed Paulis fixing the center are precisely the positive $Z$
strings. They fix both neighbors exactly when their labels annihilate
$U_i+U_j$. Hence the triple hull exponent is $\dim(U_i+U_j)$, so
$\dim(U_i\cap U_j)\le d_i+d_j-8$. With $h_{ij}=\langle s_i,s_j\rangle$
in these phases,
$$
 h_{ij}=x_i x_j(1+z),\qquad |z|\le 2^{d_i+d_j-8}-1.       \tag{3}
$$
The one comes from the origin. All other terms in the intersection
have modulus one after division by $x_i x_j$.

In particular two incident edges of value four force $h_{ij}=1/16$.
Two incident edges of value five force $|h_{ij}|\le1/8$.

## The Gram test

Let $G$ be the four by four Gram matrix, $S=\operatorname{tr}(G^2)$
and $w=\sum_i|\langle s_i,f\rangle|^2$. If $G\ge cI$ for $c>0$ then
$w\ge c$. Indeed $f=Vv$ for the matrix $V$ of columns $s_i$, so
$w=v^*G^2v\ge c v^*Gv=c$. By S44140(1),
$\psi\ge w^4/(4S^2)$. It suffices to show
$$
                       c^2>S/16.                        \tag{4}
$$

### No edge of value four

By (3) the graph of edges of value five is triangle-free. On four
vertices this graph is bipartite, with parts of sizes $p,q$ where
$pq\le4$. Its adjacency matrix $A$ has norm at most two: the
off-diagonal rectangular block has Hilbert-Schmidt norm at most
$\sqrt{pq}$. There are at most four such edges. With $J$ the matrix
of ones, entrywise we have
$$
 |G-I|\le (J-I)/8 + (17/96-1/8)A,
$$
since $1/\sqrt{32}<17/96$. Applying the right side to the absolute
values of the coordinates in the quadratic form gives
$G\ge cI$ with $c=1-3/8-2(17/96-1/8)=25/48$. Also
$S\le4+2(4/32+2/64)=69/16$. This proves (4).

### An edge of value four

All edges of value four have a common endpoint. Indeed they meet
pairwise and (3) excludes a triangle. There are at most three such
edges. If at most two, $S\le4+2(2/16+4/32)=9/2$. If three, (3)
gives $S=4+2(3/16+3/256)<9/2$. Take $c=17/32$, which satisfies (4).
We prove $G\ge cI$.

Use the common endpoint as center. Put $x_i=0$ on a zero overlap.
For each of the other three vertices record
$t_i=\min(d_i-4,4)$, with $t_i=4$ on a zero overlap. At least one
index is zero, so list them as $0,u,v$. Put $\delta=1-c=15/32$.
The Schur complement at the center in $G-cI$, multiplied by the
positive number $1024\delta$, has entries
$$
 D_i=1024(\delta^2-x_i^2),\qquad
 F_{ij}=1024(\delta h_{ij}-x_i x_j)\quad (i\ne j).
$$
Use the following integer bounds.
$$
\begin{array}{c|rrrrr}
 t&0&1&2&3&4\\ \hline
 a_t&161&193&209&217&221\\
 b_t&34&46&62&87&101
\end{array}
$$
We have $D_i\ge a_{t_i}=225-2^{6-t_i}$. For the off-diagonal terms
let $k=t_i+t_j$. For $k<4$ both neighbors have nonzero overlap with
the center. By (3),
$$
 |F_{ij}|\le64\cdot 2^{-k/2}\big(1-\delta+\delta(2^k-1)\big)
             \le b_k.
$$
The four quantities before rounding up are $34,32\sqrt2,62,61\sqrt2$.
For $k\ge4$ no edge between two leaves has value four, so
$$
 |F_{ij}|\le480(17/96)+64\cdot 2^{-k/2}\le101.
$$
When $u=v=4$ the bound on their mutual entry improves to $89$.

Use positive weights in the order $0,u,v$.

* If at least one of $u,v$ is below four, choose $(20,17,17)$.
  The first row has $161\cdot20>(87+101)\cdot17$.
  Each other row has $17a_t>20b_t+17\cdot101$. The five differences
  are $340,644,596,232,20$.
* If $u=v=4$, choose $(9,7,7)$. The checks are
  $161\cdot9>2\cdot101\cdot7$ and
  $221\cdot7>101\cdot9+89\cdot7$.

Thus in each row the diagonal times its weight exceeds the sum of
the off-diagonal moduli times their respective column weights.
Multiplying on both sides by the diagonal matrix of weights gives a
strictly diagonally dominant Hermitian matrix with positive diagonal.
It is positive definite by bounding each cross term with the sum of
two squares. Inverting the scaling and undoing the Schur complement
proves $G\ge cI$, as required.

In both Gram cases (4) gives $\psi>1/1024$. All possibilities
contradict the assumed upper bound.
