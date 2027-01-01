# Short vectors in every dimension

Use the complex lattice $L_n$ of S45101 with $\varphi=1+i$.
All sizes below are **squared** norms. A minimal vector has size one
and is a stabilizer vector by S45901(1). We will show that every vector
of size strictly between one and two is a sum of two minimal vectors,
and every vector of size two is a sum of at most three. We use only
the minimal-vector part of S45901. In particular we need no theorem
listing the short norms.

## Conventions and elementary facts

Put $\omega=\varphi/\sqrt2$. By the recursion, $L_n$ is the Gaussian
integer span of tensor words in
$e=(1,1)/\sqrt2$ and $v=(0,\varphi)/\sqrt2$. In particular:

* It is closed under tensor products (with dimensions added). Permuting
  qubits preserves it. Inner products lie in $\varphi^{-n}\mathbb Z[i]$
  since this holds per factor with exponent one. Hence each squared norm
  lies in $2^{-\lfloor n/2\rfloor}\mathbb Z$, by taking the real
  intersection of that fractional ideal.
* $2^{n/2}b$ has Gaussian integer entries for $b\in L_n$, all congruent
  modulo $\varphi$. In the tensor basis only the all-$e$ word survives
  modulo $\varphi$ after scaling.
* We may change Clifford frames, choosing a global phase preserving the
  lattice. In fact $S=\operatorname{diag}(1,i)$ sends $(e,v)$ to
  $(e+iv,iv)$, and $\omega H$ sends them to
  $(\varphi e-v,ie-\varphi v)$ for the ordinary Hadamard $H$.
  Both have finite order. A controlled $X$ or $Z$ preserves the
  condition that the two halves before division by $\sqrt2$ are
  congruent modulo $\varphi L_{n-1}$, by S45101(2).
  These gates suffice to take any signed nonidentity Pauli to $Z_1$:
  rotate the factors to $Z$, cancel all but one by controlled additions
  and change the sign by $X$ if needed. Repeating on the unfixed
  qubits takes any stabilizer ray to the all-zero ray. All changes of
  frame preserve absolute Pauli expectations up to permutation.

A stabilizer state has uniform modulus on an affine support of size
$2^d$. Indeed its diagonal stabilizers impose affine constraints, and
the translation parts of all stabilizers fill the parallel space of the
solution set. For the latter assertion, if the diagonal subgroup has
rank $m-d$ on $m$ qubits, the translation image has rank $d$ and
commutation puts it inside that parallel space. Translations preserve
moduli. For full support one can remove the phases by diagonal Clifford
gates fixing the all-zero vector. To see this, choose a stabilizer with
each unit translation $e_j$. The amplitude ratio across that translation
is $i^{a_j}(-1)^{z_j\cdot x}$. Commutation gives
$(z_j)_k=(z_k)_j$, and applying the translation twice gives
$a_j=(z_j)_j\pmod2$. Thus the phase relative to zero is
$i^{\sum_j a_jx_j}(-1)^{\sum_{j<k}(z_j)_kx_jx_k}$, removable by $S$
and controlled $Z$ gates.

If $p,r\in L_m$ are minimal and $1<\|p+r\|^2<2$, take $p$ to the
all-zero ray. The support of $r$ contains zero and has size $2^d$.
The overlap $z=\langle p,r\rangle$ has $|z|^2=2^{-d}$ and lies
in $\varphi^{-m}\mathbb Z[i]$. Thus $z=u\varphi^{-d}$ with a
Gaussian unit $u$, since the only Gaussian prime above two up to units
is $\varphi$. Consequently
$$
 \|p+r\|^2=2-2^{1-\lceil d/2\rceil},\qquad d\ge3. \tag{1}
$$
In particular this size is either $3/2$ (then $d=3,4$) or at least
$7/4$. This is the two-term calculation behind S45740.

## The maximal split

We prove both assertions by induction on $n$. At $n=0$, a Gaussian
integer of size two is a sum of two units and there are no intermediate
sizes. Suppose $n\ge1$ and $1<N=\|b\|^2\le2$. Put $m=n-1$.
For a nonidentity Hermitian Pauli $Q$ write $q_Q=\langle b,Qb\rangle$.
If some $|q_Q|=N$, take the signed Pauli fixing $b$ to $Z_1$. Then
$b=(\varphi c,0)/\sqrt2$ with $c\in L_m$ of the same size, and the
embedding $c\mapsto(\varphi c,0)/\sqrt2$ takes minimal vectors to
minimal vectors. Induction applies.

Otherwise let $s=\max_{Q\ne\pm I}|q_Q|$. By S45900(4) we have
$0<s<N$ and $N^2\le(2^n+1)s^2$. Choose signs and a frame so
$$
 b=(a,a')/\sqrt2,\quad a,a'\in L_m,\quad a-a'\in\varphi L_m,
 \qquad \|a\|^2=t=N-s,\quad \|a'\|^2=N+s.
$$
This works because the two halves for any Pauli in its own frame have
sizes $N\pm q_Q$. Every nonidentity Pauli $P$ on the last $m$ qubits
satisfies
$$
 \langle a,Pa\rangle=q_{I\otimes P}+q_{Z\otimes P},\qquad
 \langle a',Pa'\rangle=q_{I\otimes P}-q_{Z\otimes P}. \tag{2}
$$

Suppose $t>1$. Since $t<2$, induction gives $a=p+r$ with $p,r$
minimal. In the frame of (1), a $Z$ fixing the first ray and
nonconstant on the support of the second has expectation
$1+2\operatorname{Re}z=t-1$ on $a$. Thus $t-1\le2s\le 4-2t$.
So $t\le5/3$, and (1) forces $t=3/2$. If $d<m$, a nonidentity
diagonal Pauli fixes both rays pointwise, giving $t\le2s\le1$,
impossible. Hence $d=m\in\{3,4\}$ and $n\le5$.

For $N<2$ this is already impossible. The norm spacing above forces
$N=7/4$ and $s=1/4$, whereas $49>2^n+1$. We will exclude the
endpoint possibility $N=2,t=3/2$ below.

## A minimal half and the hyperplane argument

Consider $t=1$. Swap the halves and rotate the minimal half on the
last $m$ qubits, writing $b=(u,\theta|0^m\rangle)/\sqrt2$ with
$|\theta|=1$ and $\|u\|^2=2N-1$. For every $x\in\mathbb F_2^m$
and Gaussian unit $\eta$,
$$
 p_{x,\eta}=(\eta\theta |x\rangle,\theta |0^m\rangle)/\sqrt2
 \quad\text{is minimal},\qquad
 \|b-p_{x,\eta}\|^2=N-\operatorname{Re}(\bar\eta\bar\theta u(x)).
$$
Indeed $X^x-I$ maps the lattice into $\varphi L_m$ by S45101(2)
and every unit is congruent to one modulo $\varphi$. The residual is
in the isometric image $(\varphi L_m,0)/\sqrt2$. Some choice reduces
the size strictly since $u\ne0$. At $N=2$ this proves the three-term
bound by induction.

Let $N<2$ and assume no residual is minimal. Every strictly smaller
residual has size at least $3/2$ by induction and (1), since it cannot
be zero. Thus $h=2N-3$ is in $(0,1)$, and choosing the four phases
bounds each real and imaginary component of $\bar\theta u(x)$ in
absolute value by $h/2$. Consequently, for $D=2^m$,
$$
 f(x)=|u(x)|^2\le h^2/2,\qquad \sum_x f(x)=2+h. \tag{3}
$$
This rules out $m=0$. Write $\widehat f(z)=\sum_x(-1)^{z\cdot x}f(x)$.

For every $z\ne0$, use (2) with $P=Z^z$ and the new ordering of
the halves. The two expectations are $(\widehat f(z)\pm1)/2$.
The larger absolute value is $(1+|\widehat f(z)|)/2\ge1/2$.
The corresponding smaller half has positive size strictly less than
$3/2$, so has size one by induction and (1). Hence
$|\widehat f(z)|=h$. Of the two affine hyperplanes for $z$, one has
$f$-mass one and the other mass $1+h$. The first hyperplane, say
$H_z$, cuts out a minimal vector: for $\widehat f(z)>0$ take the
minus projection of $I\otimes Z^z$, and for $\widehat f(z)<0$ the
plus projection of $Z\otimes Z^z$. Each excludes the second half.
Multiplying the projection by $\varphi$ puts it in $L_n$ by S45900(1)
and gives size one. Thus $f$ is uniform on the support in $H_z$,
with nonzero value the reciprocal of a power of two.

Two distinct $H_z,H_w$ meet in positive mass. Their symmetric
difference is a hyperplane for $z+w$, of mass at most $1+h<2$.
Moreover every point $y$ of the support lies in some $H_z$. Otherwise
$(-1)^{z\cdot y}\widehat f(z)=h$ for every $z\ne0$, so Fourier inversion
gives $f(y)=h+2/D$, contradicting (3). Thus $f=1_U/L$ for a subset
$U$ and a power of two $L$, with $1_U$ its indicator.

Now $c=hL$ is a positive integer since it is the absolute value of each
nontrivial Fourier coefficient of $1_U$. The support is proper since
$c>0$. Subtract Fourier inversion for $1_U$ at a point outside $U$
from that at a point in $U$. This shows $c\mid D$. Hence $c$ is a
power of two, and $h=1/R$ for a power of two $R\ge2$.
By (3) and Parseval,
$$
 L\ge2R^2,\qquad
 \frac{2+h}{L}=\sum_x f(x)^2=h^2+\frac{4(1+h)}D.
$$
It follows that $L<(2+h)R^2<4R^2$, hence $L=2R^2$.
Substitution gives $D=8R^2(R+1)$, impossible because $R+1$ is odd
and greater than one. This proves the two-term assertion.

## The remaining endpoint split

Suppose $N=2$, $s=1/2$, $t=3/2$, $d=m\in\{3,4\}$ in (2).
For every nonidentity Pauli the smaller half has size in $[3/2,2]$.
If below two it must have size $3/2$: induction and (1) apply with
support dimension at most four. Thus every such $q$ is $0$ or
$\pm1/2$.

Put $D=2^m$. Take $p$ to the all-zero ray and use the full-support
phase removal above. Then
$$
 a=\theta(|0^m\rangle+\mu|{+}^m\rangle),\qquad
 |\theta|=|\mu|=1,\qquad \operatorname{Re}\mu=-\sqrt D/4.
$$
Every nonidentity $Z^z$ on these $m$ qubits has expectation $1/2$
on $a$. By (2) exactly one of the two corresponding $q$'s equals
$1/2$ and the other is zero. Therefore
$|\langle a',Z^z a'\rangle|=1/2$.

Write $u=\sqrt D\,a'$. Its Gaussian integer entries are all nonzero
modulo $\varphi$: the scaled entries of $a$ away from zero are
Gaussian units, all scaled entries of $a$ agree modulo $\varphi$,
and $a'-a\in\varphi L_m$. Thus the real and imaginary parts have
opposite parity. We may write $|u_x|^2=1+4w_x$ for nonnegative
integers $w_x$. Since $\|a'\|^2=5/2$, the diagonal expectations give
$$
 \sum_x w_x=3D/8,\qquad |\widehat w(z)|=D/8\quad(z\ne0),\qquad
 \sum_x w_x^2=D(D+8)/64.
$$
The last equality is Parseval. At $D=8$ this gives $2<3$ for the
sum of squares versus the sum, impossible. At $D=16$ both sums are
six. Thus exactly six entries of $u$ have squared modulus five, and
the others have squared modulus one.

Here $\mu=-1$, and $\theta$ is a Gaussian unit, so set $\theta=1$
by a common unit. Applying $H^{\otimes4}$ on the last four qubits
preserves the lattice (the phase correction is $\omega^4=-1$)
and sends $a$ to $-a$. The preceding calculation therefore applies
also to $v=H^{\otimes4}u$.

For $P=i^{x\cdot z}X^x Z^z$ (take $x\cdot z$ modulo two), direct
expansion gives
$$
 4\langle a,Pa'\rangle
    =i^{x\cdot z}\big((-1)^{x\cdot z}u_x-v_z\big).
$$
The real and imaginary parts on the left are four times the expectations
of $X\otimes P$ and $Y\otimes P$ on $b$. They lie in $\{0,\pm2\}$.
Thus $u_x$ and $v_z$ have the same componentwise parity for every
$x,z$, and each component of the signed difference has absolute value
at most two. Use the component of even parity. In this component there
are six entries of magnitude two in each array, on sets $I$ and $J$,
respectively. All other entries of this component vanish. Write
$\sigma_x,\tau_z$ for the signs on these sets. An opposite pair
after signing would give magnitude four, so
$$
 (-1)^{x\cdot z}\sigma_x=\tau_z\qquad(x\in I,z\in J).
$$
But $\sigma 1_I$ has squared norm six, so its unnormalized Walsh
transform has squared norm $16\cdot6$, while the six coordinates in
$J$ alone contribute $6\cdot6^2$. This contradiction finishes the
induction, including the endpoint.

## Extent and flat products

Set $C_2=\log 4/\log(3/2)$. A sum of $k$ minimal vectors has extent
at most $k^2$ by the defining squared coefficient cost. For size one
this gives one, and in the open interval $(1,2)$ the bound is four
with $N\ge3/2$ by (1). At size two it gives nine, less than $2^{C_2}$:
$3^{10}<2^{16}$ gives $C_2>10/3$ and $9^3<2^{10}$. Tensoring these
decompositions therefore proves $\xi(b)\le\|b\|^{2C_2}$ for every
nonzero tensor product with all factor sizes at most two.

For $b_0=|0000\rangle-|{+}{+}{+}{+}\rangle$, S45743 gives lattice
membership, size $(3/2)^j$ and extent $4^j$ for $b_0^{\otimes j}$.
By S43191(2) its maximum squared overlap with a unit stabilizer state
is $(3/2)^j(3/8)^j=(9/16)^j<2$. Thus these products are flat,
and no exponent below $C_2$ works on the flat subfamily even allowing
a fixed prefactor.
