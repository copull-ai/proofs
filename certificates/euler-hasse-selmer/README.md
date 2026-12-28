# Euler factors, the Hasse inequality and Monsky matrices

For an integral Weierstrass model and a prime $p$, let $a_p=p+1-N_p$, where $N_p$ counts solutions modulo $p$ including the point at infinity. The [local polynomial](proof/UnifiedBSDCrystal.lean#L1156) is $1-a_p T+d_p T^2$, with $d_p=p$ when $p$ does not divide the model discriminant and $d_p=0$ otherwise.

* [Euler coefficients](proof/UnifiedBSDCrystal.lean#L1479). The formal reciprocals determine a [unique sequence](proof/UnifiedBSDCrystal.lean#L1679) with $a_0=0$ and $a_1=1$. For every $n\ge 1$, $a_n$ is the product of the coefficients at the exact prime powers dividing $n$. Thus $a_{mn}=a_m a_n$ for coprime $m,n$. The [word representation](proof/UnifiedBSDCrystal.lean#L2735) gives each coefficient modulo $2^{64}$.
* [Hasse test](proof/UnifiedBSDCrystal.lean#L2490). For all `UInt64` inputs $p$ and $|a|$, `fullCheck` is zero exactly when $a^2\le4p$ over the integers. The theorem establishes correctness of the integer test. It does not derive the bound for arbitrary elliptic curves.
* [Monsky matrix](proof/UnifiedBSDCrystal.lean#L1207). For the congruent number curves $y^2=x^3-d^2x$, the proof studies the binary matrix used in 2-Selmer computations. Its [kernel size](proof/UnifiedBSDCrystal.lean#L2305) is a power of two. When $d$ is a [prime congruent to $3$ modulo $8$](proof/UnifiedBSDCrystal.lean#L3159), the kernel over $\mathbb F_2$ has size one.

The results concern formal coefficients and finite matrices. Identification with a Selmer group, analytic continuation and the Birch and Swinnerton-Dyer conjecture lie outside the scope of the proof.

## Motivation

Following the release of the multi-file [BSD formalization in OpenAI’s openai/math](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/formalization.yaml#L1249-L1251) (Lean 4.34.1 and Mathlib), we examined its discrete arithmetic layer with the goal of contributing a compact, zero-dependency verification artifact. While the upstream development addresses the full Mathlib setting, this directory reformulates and proves the finite and arithmetic statements above in a single standalone Lean 4.36.0 file (built-in prelude only, no explicit imports, no axiom dependencies across its 652 module constants), accompanied by an ISO C99 checker. The Lean file also incorporates the author’s earlier residue lemmas.

## Verification

Lean checks [selected coefficients for six models](proof/UnifiedBSDCrystal.lean#L1693). The [ISO C99 program](bsd_euler_selmer_cert.c) checks $a_1,\ldots,a_{256}$ for each model, the matrices for all 4,056 positive odd squarefree $d<10\,000$ and the single-prime cases for odd primes below one million. It embeds eight unboxed `UInt64` functions [checked against Lean 4.36.0 output](../../scripts/slice_verbatim.c). The surrounding C arithmetic and tables are checked separately from the Lean proofs.

Run from the repository root with the [pinned tools](../../README.md#reproduce-the-lean-checks). The C program exits silently with status zero on success.

```sh
./scripts/recheck.sh --strict-lexical --elegance certificates/euler-hasse-selmer
out=$(mktemp -d)
cc -std=c99 -O2 -pedantic-errors certificates/euler-hasse-selmer/bsd_euler_selmer_cert.c -o "$out/check" && "$out/check"
```

## Licensing

The Lean source and the C99 program carry `LicenseRef-NatsukiYamaguchi-Academic-NC-1.0 AND CC-BY-NC-4.0`.
See the [evaluation license](../../LICENSES/LicenseRef-NatsukiYamaguchi-Academic-NC-1.0.txt), [CC BY-NC 4.0](../../LICENSES/CC-BY-NC-4.0.txt) and [repository notices](../../LICENSE).
