# Three-sunflower-free capacity [49a]

In the problem of [Erdős and Szemerédi (1978)](https://doi.org/10.1016/0097-3165(78)90060-2), let $f(n)$ be the largest size of a family of subsets of $[n]$ containing no three distinct sets with equal pairwise intersections.

$$C_{49} = \limsup_{n\to\infty} f(n)^{1/n} \ge \frac{15749384658}{10000000000} = 1.5749384658.$$

[`Petals.sunflowerCapacity`](proof/SunflowerCapacity.lean#L8694) proves the bound via rational cuts, [`Petals.lengthBound`](proof/SunflowerCapacity.lean#L8698) gives $15749384658^n \le K \cdot 10000000000^n f(n)$ for some fixed $K>0$ and all $n$, and [`verify.c`](verify.c) independently checks the finite certificate in ISO C99.

```sh
./scripts/recheck.sh --strict-lexical --elegance certificates/sunflower-capacity
out=$(mktemp -d)
cc -std=c99 -O3 -pedantic-errors certificates/sunflower-capacity/verify.c -o "$out/verify" && "$out/verify"
```

[MIT license](../../LICENSES/MIT.txt) · [Natsuki Yamaguchi](https://copull.ai) · [Copull proofs](https://github.com/copull-ai/proofs)
