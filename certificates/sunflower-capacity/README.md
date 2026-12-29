# Three-sunflower-free capacity [49a]

In the [three-sunflower problem](https://doi.org/10.1016/0097-3165(78)90060-2), let $f(n)$ be the largest size of a family of subsets of $[n]$ in which no three distinct members have equal pairwise intersections.

$$C_{49} = \limsup_{n\to\infty} f(n)^{1/n} > \frac{15861010844}{10000000000} = 1.5861010844.$$

In Lean 4.36.0, [`Petals.sunflowerCapacity`](proof/SunflowerCapacity.lean#L67286-L67291) proves both the [strict rational cut](proof/SunflowerCapacity.lean#L108-L110) and [existence of an ordinary family](proof/SunflowerCapacity.lean#L1652-L1655) of size greater than $1.5861010844^n$ for every sufficiently large $n$. The proof constructs weighted codes, cancels common factors by finite products and passes to binary words. Products of a fixed block and padding cover all sufficiently large lengths.

The independent [ISO C99 verifier](verify.c#L1099) checks the finite projections, multiplicities and integer inequalities for all 497 contacts. It returns zero on success and prints `ACCEPT C49>=15861010844/10000000000` in a hosted build.

```sh
./scripts/recheck.sh --strict-lexical --elegance certificates/sunflower-capacity
out=$(mktemp -d)
cc -std=c99 -O2 -pedantic-errors certificates/sunflower-capacity/verify.c -o "$out/verify" && "$out/verify"
```

[MIT license](../../LICENSES/MIT.txt) · [Natsuki Yamaguchi](https://copull.ai) · [Copull proofs](https://github.com/copull-ai/proofs)
