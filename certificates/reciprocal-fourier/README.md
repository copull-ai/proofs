# Reciprocal Fourier extremal constant [97a]

In the normalization of [Carneiro, Milinovich and Soundararajan](https://doi.org/10.4171/CMH/467),

$$\mathcal{C}^{+}(4) \le \frac{58750877409459}{50000000000000}, \qquad C_{97a} = \frac{1}{\mathcal{C}^{+}(4)} \ge \frac{50000000000000}{58750877409459}.$$

[`proof/ReciprocalFourierBound.lean`](proof/ReciprocalFourierBound.lean#L20343) proves both inequalities in `FourierBound.reciprocal_fourier_bound` under `OField`, `TrigPair` and `FourierBound.IntegralLaws`, and [`verify.c`](verify.c) independently checks the numerical certificate in ISO C99.

```sh
./scripts/recheck.sh --strict-lexical --elegance certificates/reciprocal-fourier
out=$(mktemp -d)
cc -std=c99 -O3 -pedantic-errors certificates/reciprocal-fourier/verify.c -o "$out/verify" && "$out/verify"
```

[MIT license](../../LICENSES/MIT.txt) · [Natsuki Yamaguchi](https://copull.ai) · [Copull proofs](https://github.com/copull-ai/proofs)
