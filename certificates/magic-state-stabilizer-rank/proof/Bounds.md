# Controlled phases and exact stabilizer rank

Natsuki Yamaguchi (Copull) | https://copull.ai | https://github.com/copull-ai/proofs

A stabilizer rank is the minimum number of pure stabilizer rays whose complex span contains the target. We allow entanglement across all copies and arbitrary complex coefficients. We omit normalization except in inner products between states of norm one.

The two block amplitudes are

$$
 c(x)=i^{x_1x_2},\qquad f(x)=(-1)^{x_1x_2x_3}.
$$

The following intervals have different dependencies.

| Block | One copy | Two copies | Three copies | Four copies |
| --- | ---: | ---: | ---: | ---: |
| CS | 2 | 3 | 6 | 8 to 9 |
| CCZ | 2 | 4 | 8 | 10 to 16 |

Sections 1 to 3 derive the first two columns and the product upper bounds. The four-copy **lower** bounds use the following two prior three-copy theorems from the frozen [stabilizer rank repository](https://github.com/unitaryfoundation/stabrank/tree/3e4cef9649152164f6e19599fede16f5a2b1089e).

* [Yuchen Liu, three controlled-S states](https://github.com/unitaryfoundation/stabrank/blob/3e4cef9649152164f6e19599fede16f5a2b1089e/research/cs_cube_lower_six/README.md) gives $\chi(c^{\otimes3})\ge6$.
* [Dev D. Goyal, three CCZ states](https://github.com/unitaryfoundation/stabrank/blob/3e4cef9649152164f6e19599fede16f5a2b1089e/research/ccz_m3_rank8/proof.md) gives $\chi(f^{\otimes3})\ge8$.

Each three-copy upper endpoint follows by multiplying a two-copy identity by a one-copy identity. The two large three-copy exclusions are inputs to this note. The included C program regenerates the local data, the two-copy exclusions and the arithmetic of the four-copy arguments. The Lean source proves the structural results identified in the [verification map](../README.md). The statements below concern the ordinary complex-valued rank even where the Lean calculation is expressed over Gaussian integers.

## 1. Rays, slices and quotients

Use binary strings with the least significant digit first. Write

$$
 P(x,z)=i^{|x\mathbin{\&} z|}X^x Z^z,\qquad
 [(x,z),(x',z')]=x\cdot z'+z\cdot x'.
$$

Here the exponent counts positions and the dot products are binary. A check of a stabilizer is a signed Hermitian Pauli fixing it. The unsigned labels form a maximal isotropic space $L=L^\perp$ of dimension $n$. Conversely, consistent signs on these labels pick a line. Indeed, the average of all signed checks is an orthogonal projector of trace one. This also proves the eigenlabel test in `eigen` and `ray`. A nonzero vector fixed up to sign by at least $2^n$ distinct labels is a stabilizer, since two anticommuting operators cannot have a common eigenvector. The zero vector passes the separate test `one_or_zero`.

### Affine coordinates

Let $W$ be the translation image of $L$. The diagonal labels are exactly $W^\perp$, by commutation and dimension. Their signs force the support into one coset of $W$, and translations fill that coset. In coordinates $y$ on a basis of $W$, the nonzero amplitudes up to a common factor are

$$
 i^{\sum_j a_j y_j+2\sum_{j<k}b_{jk}y_jy_k},
 \qquad a_j\in\mathbb Z/4,\quad b_{jk}\in\mathbb F_2.
$$

To see this, add the selected basis translations in order. Each step adds a constant and twice a linear function of the earlier choices to the exponent. Conversely, differentiation along any basis translation gives a constant plus twice a binary linear form. Extend that form to the ambient space to obtain a Pauli check. These checks and the diagonal constraints have $n$ independent labels. Affine substitution preserves this description because XOR modulo four is the sum of the bits minus twice the pairwise products.

The intrinsic predicate `Ray` uses closure under ternary addition and equality of the two products on every binary cube, including repeated directions. Over the complex numbers these conditions give the same scaled columns. Indeed, on a nonempty support the closure gives a coset. Normalize a basepoint to one. Repeating one direction three times shows that each entry on the coset is a fourth root of unity. Write the exponent as a function to $\mathbb Z/4$. The cube relation says that all third finite differences vanish. Thus the second differences are constant. They are even because twice a direction is zero, so applying its difference twice gives minus twice the first difference. Equivalently, for a mixed difference $D_jD_k$, translation in direction $j$ leaves the value fixed and also negates it. The value is therefore 0 or 2. Add the directions one at a time to recover the displayed polynomial. The converse follows by differencing that polynomial. The zero column is included for padding.

`dictionary` enumerates exactly one reduced row basis per translation space. Setting the pivot digits of the offset to zero gives one coset representative. `emit` inserts every phase choice and normalizes the first occupied entry to one. The complete arrays are sorted and compared. The counts by support dimension are

| Sites | Dimension 0 | 1 | 2 | 3 | 4 | Sum |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 1 | 2 | 4 | | | | 6 |
| 2 | 4 | 24 | 32 | | | 60 |
| 3 | 8 | 112 | 448 | 512 | | 1,080 |
| 4 | 16 | 480 | 4,480 | 15,360 | 16,384 | 36,720 |

For a second count, extend an $n$-site array by one digit. A constant digit gives two choices. Otherwise both slices are nonempty. The slice at zero determines the phase polynomial on a support of dimension $k$. The other slice is translated by one of $2^{n-k}$ cosets. Fixing a representative, it has a relative phase of the form $i^a(-1)^{l(y)}$, with $4\cdot2^k$ choices. This gives the free-digit multiplier $4\cdot2^n$, independent of $k$. Starting at $R_0=1$ yields $R_{n+1}=2R_n+4\cdot2^nR_n$. Lean proves the recurrence from this two-branch counting rule. The C enumeration uses the independently described row bases.

### Exact elimination

For a line represented by $s$ with $s(p)=1$, let

$$
 Q_s g=g-g(p)s.
$$

Its kernel is precisely that line, even with Gaussian integer coefficients. A sum of at most $k+1$ scaled columns exists exactly when some $Q_s g$ is a sum of at most $k$ projected columns. Forward, remove a summand by choosing its own line. Backward, lift each projected column and use the kernel for the remaining difference. The program also performs the dual calculation, projecting dictionary rays along the target. A zero image would prove rank one. For two distinct normalized dictionary rays, proportional nonzero images are equivalent to a two-term decomposition. Indeed, proportionality produces a multiple of the target which is nonzero by independence of the rays. The converse follows by projection. Cross products of Gaussian integers test proportionality exactly.

For each one-copy target all dictionary images are nonzero. Each gives 15 colliding pairs. For CCZ, seven pairs have supports of sizes four and four, and eight have sizes one and eight. For CS the corresponding counts are three and eight, with four further pairs. The elementary decompositions

$$
 c=1+(i-1){\bf1}_{11},\qquad f=1-2{\bf1}_{111}
$$

give rank two. The cube obstruction in Lean works on the two actual targets.

## 2. Upper identities

With $p=x_1x_2$ and $q=y_1y_2$,

$$
 2c(x)c(y)=(1+i)+(1-i)(-1)^{p+q}-4{\bf1}_{p=q=1}.
$$

All three terms are scaled quadratic rays. The factor 2 keeps the calculation integral. For two CCZ blocks use

$$
 f(x)f(y)=1-2{\bf1}_{x=111}-2{\bf1}_{y=111}+4{\bf1}_{x=y=111}.
$$

Tensor products of stabilizers are stabilizers. The checker verifies each summand by counting eigenlabels and all entries of the one-, two- and four-block identities. The latter have 9 and 16 terms, respectively.

## 3. Two-copy lower bounds

Measuring a Pauli on a stabilizer gives zero or a stabilizer up to scale. A deterministic check gives the assertion immediately. Otherwise the commutator with the measured label is a nonzero functional on $L$. Keep its kernel of dimension $n-1$ and adjoin the measured label with the selected sign. This gives $n$ independent checks. A stabilizer bra can likewise be contracted by measuring its independent checks and discarding the measured factor. Restriction to affine coordinates preserves the quadratic description.

For outcome $(-1)^e$, `project` decodes an $n$-site vector onto $n-1$ sites. When $x=0$, solve $z\cdot a=e$ for the first active digit. Otherwise set the first active digit of $x$ to zero in the retained indices $a$ and take

$$
 v(a)+(-1)^{e+z\cdot(a\oplus x)}
 i^{|x\mathbin{\&}z|}v(a\oplus x).
$$

The omitted values are fixed by the eigenvalue equation. Projection and decoding are linear, and any omitted factors are common nonzero scalars.

For two CS blocks, a two-term expression would leave at most one ray after taking the outcome opposite to a check of one term. Among all 510 signed outcomes, 474 leave one unsigned eigenlabel including identity, and 36 leave two. Eight would be necessary on three sites. None gives zero. This proves the lower bound three.

For two CCZ blocks we use the opposite-outcome argument of [Goyal's two-copy proof](https://github.com/unitaryfoundation/stabrank/blob/3e4cef9649152164f6e19599fede16f5a2b1089e/research/ccz_m1_m2_lower/proof.md). Here the checker considers all cross-block outcomes directly. A cross label has nonidentity factors on both blocks. Restrict to those with a translation on at least one block. There are $2(63^2-7^2)=7840$ signed cases. If one occurs as a check of any term in a three-term expression, its opposite outcome leaves a five-site vector of rank at most two.

For such a vector, consider the unsigned labels $1,\ldots,2^d-1$ in the ten-bit encoding $x+32z$. Adding zero gives a subspace of dimension $d$. Its intersection with the five-dimensional label space of a first term has dimension at least $d-5$. For each nonzero label of the intersection, at least one outcome leaves zero or one ray by killing that term. Count both signs when both succeed. Hence at least $2^{d-5}-1$ signed outcomes must succeed. Pad a shorter expression with zero coefficients, using arbitrary stabilizer directions, to include the zero vector.

`fails_at` checks successive dimensions. The first failures at $d=6,7,8,9,10$ number **6076, 196, 784, 672, 112**. They sum to 7840. A known two-column vector passes all five tests. Thus all cross checks of a proposed original term must be diagonal. Checks trivial on a given block form an isotropic group of order at most eight. Their union for the two blocks has at most 15 elements, including identity. At least $64-15=49$ checks must be diagonal. The diagonal subgroup has order a power of two, so all 64 are diagonal. Such a column is supported on just one point. Three point columns cannot cover even four different nonzero entries. This proves the lower bound four.

## 4. A common four-copy obstruction

Here $g$ denotes the normalized one-block state and $n$ the total number of qubits. Suppose $K$ normalized stabilizer columns span $g^{\otimes4}$, where $K=7$ for CS and $K=9$ for CCZ. A shorter independent set can be extended to $K$ independent columns with computational basis vectors.

Call a block ray dark if it is orthogonal to $g$. For each nonidentity local Pauli $P$, `local_tests` finds a dark ray $b_0$ such that $b=P b_0$ has nonzero overlap with $g$. It also checks $\langle b|P g\rangle=0$. There are six dark rays for CS and 154 for CCZ. This calculation covers every nonidentity Pauli, including those of zero expectation.

Suppose two columns share a signed nonidentity check $R$. On some block its local factor $P$ is nonidentity. First project onto $(I-R)/2$, then contract that block against $b$. Both columns vanish. In the action on the target the term involving $R$ vanishes after contraction, leaving a nonzero multiple of $g^{\otimes3}$. This would give at most $K-2$ columns for the three-copy problem. The cited theorems exclude five columns for CS and seven for CCZ. Hence **no two columns share a signed nonidentity check**. This elimination extends the argument in [Mizar-107's four-copy CS proof](https://github.com/unitaryfoundation/stabrank/blob/3e4cef9649152164f6e19599fede16f5a2b1089e/research/cs_m4_bell/proof.md).

Let $A,B$ be distinct columns and $L,M$ their unsigned spaces. The relative sign on $L\cap M$ is a character. The product signs intrinsic to multiplying two commuting Paulis cancel between the columns. By the preceding paragraph its kernel is zero. Thus this intersection is either zero or one-dimensional with disagreeing signs. Taking a trace of the product of the check projectors gives

$$
 |\langle A|B\rangle|^2
   =2^{-n}\sum_{h\in L\cap M}\sigma_A(h)\sigma_B(h).
$$

For zero intersection the overlap and all Pauli-translated overlaps have magnitude $2^{-n/2}$. For a line, the overlap is zero. A Pauli translation gives magnitude $2^{(1-n)/2}$ if it anticommutes with the generator, and zero otherwise.

Take $H$ to be a positive multiple of $I-|g\rangle\langle g|$ on one block, tensored with identity elsewhere. If the columns form a matrix $S$ and $S c'=g^{\otimes4}$, then $S^\dagger H S c'=0$. Suppose a common scaling makes every diagonal at least $d$ and the squared off-diagonals at most $b$. In a row at a largest nonzero coordinate, put $m=|c'_j|^2$, let $z_i$ be the off-diagonal row terms including their coefficients, and put $k=K-1$. Then

$$
 d^2m\le \left|\sum_i z_i\right|^2
  =\sum_{i,l}\operatorname{Re}(z_i\overline{z_l})
  \le k^2 b m .
$$

The last inequality follows term by term from $2\operatorname{Re}(z_i\overline{z_l})\le |z_i|^2+|z_l|^2$. These are the data of `NullRow`. A strict reverse inequality between the integers $d^2$ and $k^2 b$ suffices to rule out the span.

### Four CCZ states

The 63 nonidentity local Paulis have 28 nonzero expectations, each $\epsilon_u/2$ for a sign $\epsilon_u$. The expansion with $g=f/\sqrt8$ is

$$
 H=I-|g\rangle\langle g|
   =\tfrac78 I-\tfrac1{16}\sum_u\epsilon_u P(u)
$$

where the sum uses just the 28 active labels. The maximum squared overlap of a local stabilizer with $g$ is $9/16$. `local_tests` checks $16|\langle v,f\rangle|^2\le9\cdot8\|v\|^2$ for all 1080 rays, with equality on eight. This also applies to the marginal of an arbitrary global stabilizer. Partial trace leaves precisely the checks on the retained block. Their normalized average is the uniform state on their joint eigenspace. Extend the commuting labels to a maximal isotropic space by choosing independent commuting labels in the symplectic orthogonal until the dimension is three. Resolving their extra signs decomposes that state as a mixture of pure local stabilizers.

Every diagonal is consequently at least $7/16=224/512$. For zero intersection the off-diagonal magnitude is bounded by

$$
 (7/8+28/16)/64=21/512.
$$

For a line the identity contributes nothing and the bound is $28\sqrt2/(16\cdot64)=14\sqrt2/512\le21/512$. The scaled row has $224-8\cdot21=56>0$. This proves

$$
 \boxed{10\le\chi(f^{\otimes4})\le16}.
$$

This mathematical interval lies outside the three-copy limit for CCZ in the frozen repository.

### Four CS states

Here $g=c/2$. On the chosen block the twelve labels $u=(x,z)$ with $x\ne0$ have expectations $\epsilon_u/2$. All other nonidentity expectations vanish. Use the operator

$$
 H=8(I-|g\rangle\langle g|)=6I-\sum_{x\ne0}\epsilon_u P(u).
$$

We first exclude a check $\epsilon_u P(u)$ on any proposed column $A$. For each $u$, `obstruction` finds a dark $b_0$ of opposite eigenvalue and an independent commuting Pauli $P(v)$ fixing its line. For all four local labels $r$ with $[r,u]=0$, $[r,v]=1$, the ray $P(r)b_0$ is bright.

Take a second column $B$ and embed $u,v$ in the full label space. If neither $v$ nor $u+v$ lies in $L_B$, then $v\notin L_B+\langle u\rangle=(L_B\cap u^\perp)^\perp$. Hence $B$ has a signed check $R$ commuting with $u$ and anticommuting with $v$. Its local restriction $r$ obeys the two tested conditions. Applying $(I-R)/2$ kills $B$. The image of $A$ still has the original eigenvalue at $u$, so contraction with $P(r)b_0$ kills it. As before the target survives. This contradicts the three-copy theorem. Every other column must therefore carry one of the two indicated labels with one of two signs. Six columns cannot occupy four distinct slots. No positive local check is possible, and every diagonal of the compressed $H$ is at least 6.

For a line intersection at most eight active labels switch the disagreement. The squared off-diagonal after multiplying by 16 is at most $2\cdot8^2=128$. For zero intersection, decompose each embedded label uniquely as $u=l(u)+m(u)$ in $L\oplus M$. The ratio

$$
 w(u)=\langle A|P(u)|B\rangle/\langle A|B\rangle
$$

is a fourth root of unity because the two fixing checks on the summands multiply to $P(u)$ up to such a factor. Squaring gives $w(u)^2=(-1)^{q(u)}$, where $q(u)=[l(u),m(u)]$. By isotropy, $q(u+v)+q(u)+q(v)=[u,v]$. Thus $q(x,z)-x\cdot z$ is one of 16 linear forms. If $j$ active probes are imaginary, the scaled real part is bounded by $18-j$ and the imaginary part by $j$, after removing the phase of $\langle A|B\rangle$. Both Lean and `cs_four` check $j\in\{4,6,8\}$. The worst squared bound is 212. The row test gives

$$
 96^2-6^2\cdot212=1584>0,\qquad
 \boxed{8\le\chi(c^{\otimes4})\le9}.
$$

The looser estimate $18^2$ fails the strict test. Distinguishing real and imaginary probes is essential to this estimate.

## 5. What the remaining arithmetic covers

For six square-root phases write $\zeta=e^{i\pi/8}$. The four Gaussian component arrays in `sheets` follow by writing $\zeta^{|x|}=\zeta^{|x|\bmod4} i^{\lfloor|x|/4\rfloor}$. The field degree over the Gaussian rationals is four, by shifting $X^8+1$ and applying Eisenstein at 2 over the rationals. A span of Gaussian columns contains this vector exactly when it contains each component. This follows by testing linear equations for the span with Gaussian rational coefficients. For integral calculations one may clear common denominators across all components.

The separate six-copy submission proves by two successive measurements that there are no weight-three checks and all weight-four checks are positive and homogeneous. Given these facts, let $A_j$ count labels of weight $j$. Two distinct checks supported on the same pair give three, and their pair cannot meet another such support in just one site by commutation. This gives $A_2\le15$. Applying equality of complementary purities to all two-site sets gives

$$
 4(15+5A_1+A_2)=15+10A_1+6A_2+A_4.
$$

Thus $A_4\ge15$. Represent a homogeneous check by the edge joining its two omitted sites and color it by its common Pauli letter. Incident distinct edges have equal color by commutation. A component of size two can contain three edges, and each larger component of size $j$ has at most $\binom j2$. `square_root_rows` checks the maximum for a disconnected graph is ten. The graph must be complete and monochromatic. For $X$ or $Y$ the positive word on mask 30 takes index 1 to 31 with unit phase. For $Z$, masks 15 and 39 force the corresponding entries to vanish. Every surviving column has equal entries on those two rows. The target values differ. `six_copy_screen` formalizes the final linear implication with the survival condition explicit.

The separate ququint submissions use positive definite comparison matrices and a norm bound. In fraction-free elimination a pivot $a>0$, a preceding divisor $b>0$ and a completed square $z^2$ give $a Q_{\rm old}=z^2+b Q_{\rm new}$. `pivot_trace` works backwards from the empty form to prove nonnegativity and the equality condition. `gram_exclusion` proves strict positivity when some square is nonzero. `five_copy_gap` checks the contradiction $370m\le q\le328m$ for $m>0$. The enumeration of Weyl outcomes, fidelity bounds and construction of the comparison matrices are in the individual submissions.
