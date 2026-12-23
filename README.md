# Copull · Lean proofs and executable examples

**Try a 50-line proof.** In [E1033.lean](pure-math/proof/E1033.lean), a graph on 23 vertices
has 133 edges. Every triangle has degree sum 34, just below the proposed bound of
34.5. This is a counterexample to the three-halves **variant** of Erdős problem 1033.

```sh
lean pure-math/proof/E1033.lean
```

[Pure mathematics](pure-math/) · [Selected proofs](selected/) · [Physics](physics/) · [Free embedded examples](industrial-classic/) · [Laboratory](https://copull.ai/)

## What is here

| Collection | Contents | Terms |
| --- | --- | --- |
| [Pure mathematics](pure-math/README.md) | 26 additional standalone Lean sources | File-specific, 9 Apache-2.0 and 17 academic and non-commercial |
| [Selected mathematics](selected/) | 30 editions with integer implementations | Academic and non-commercial evaluation, with additional choices on marked files |
| [Physics](physics/) | 30 discrete models | Academic and non-commercial evaluation |
| [Industrial classics](industrial-classic/) | 3 embedded examples | MIT |

The two mathematics collections contain **60 distinct Lean source files** by SHA-256.
A file may contribute to more than one edition. The [cross-reference table](pure-math/DUPLICATES.md)
points to the 13 already included in the selected editions.

Each of the 63 editions pairs one or more standalone Lean 4.36.0 sources with
a C99 integer kernel, an independent calculation, test records and English, German and
Japanese documentation. The additional pure mathematics files stand on their own.
Each source has zero explicit imports. Our reproducible checks report no axiom dependencies
for the named theorems. Lean's default environment is still used.

### Three starting points

- [Law 17260](pure-math/proof/Law17260.lean) rules out all binary operations of sizes
  2 through 5 for this identity and constructs an infinite tree model. These two results
  leave larger finite sizes undecided by this file.
- [Heat diffusion](physics/P11-lab-p11/) illustrates the difference between a discrete update
  and a continuum model.
- [One-count rate limiter](industrial-classic/pkg-00-starter-sample/) connects a step rule
  to a fixed-width computation.

## What you may use

For `pure-math/` check the adjacent `.lean.license` of each file. The original Apache-2.0 notices
remain in force. See the [attribution and licence notes](pure-math/README.md#licences-and-attribution).

The three industrial samples use the standard MIT licence. Keep the copyright and permission
notices in copies and substantial portions. MIT does not extend to other products. We grant no
separate patent licence, including for inventions covered by pending applications.

The selected and physics editions are free for non-commercial personal and academic research, teaching, replication
and internal prototype evaluation. Commercial use beyond evaluation requires separate permission.
Files marked with an OR expression in their sidecar may also be used under the indicated alternative.
That choice applies to the individual file. See [LICENSE](LICENSE) for the scope of each grant.

For the 63 editions, the `scope` field in `spec/sheet.json` describes local verification of a package.
It adds no conditions to the licence. The relevant licence text is in `spec/LICENSE.txt`.

## Verify

```sh
(cd selected/@11-lab-m11 && ./verify.sh)      # digest table and the bundled example
python3 scripts/verify_zero_axiom.py --all     # needs Lean 4.36.0 on PATH
sha256sum --check --quiet SHA256SUMS
```

`verify.sh` checks every file of an edition against its manifest and replays the bundled integer
experiment. The script under `scripts/` compiles each Lean original and reads the axioms of the
theorems that its records name. The public script checks named declarations. It does not rerun the formal acceptance process. The 30 selected editions refer to previously checked
originals. The 30 physics editions and three industrial samples carry formal review records.

See [LICENSE](LICENSE) and [the licence texts](LICENSES/), including the [Apache-2.0 text](pure-math/LICENSES/Apache-2.0.txt).

## What is and is not claimed

- A theorem holds under the hypotheses written in its statement. Ranges of the machine words are part of the statement.
- Discrete models are not the continuum equations. Nothing here settles the Navier-Stokes existence and smoothness problem.
- Comparisons across languages and instruction sets cover the recorded input sets; hardware timing is stated only where a record measures it.
- The priority records (`spec/PRIORITY_CLAIM.json`) state what was proved and when the local receipt was written. External time stamps and deposits are added only after release.

## 日本語

数学30件・物理30件・組込み用サンプル3件に、Lean 原本と C99 の実装、検査記録、日英独の説明書を収録しています。別枠の [純粋数学26原本](pure-math/) は単独で検算できます。利用条件は各ファイルに添えた許諾表示をご確認ください。
公式サイトは https://copull.ai です。各実装のフォルダで `./verify.sh` を実行すると、全ファイルの照合と同梱の整数実験を再生します。
定理は文に書かれた仮定のもとで成り立ちます。離散モデルは連続体の方程式そのものではなく、ナビエ–ストークス方程式の公式問題は未解決のままです。

## Editions

These hashes identify the corresponding distribution archives. Use the root `SHA256SUMS` to check this Git tree. Titles indicate topics. For exact hypotheses and results, consult the Lean statements and the scope records.

| Folder | Title | SHA-256 of the archive |
| --- | --- | --- |
| `industrial-classic/pkg-00-sha256-stream` | One digest, any split. | `c54e516c6ef5baed5be7c81b0d6026e0cd2fdbfd0b12a7a8ee135dad2c262b56` |
| `industrial-classic/pkg-00-starter-sample` | One-count rate limiter | `7315177882a65555702cf5c7b9320a9fe76af9e3d69effd468f6c0f4380c0fed` |
| `industrial-classic/pkg-00-wordguard` | 32-bit match, select and clear | `402b3f862174329bef9a32f7186dd3e3d65ffd771a2ce9ebd053b07150d1eb78` |
| `physics/P01-lab-p01` | Energy loss in a two-mode shear | `da2eed6f69b0a3a21fb5bf33a8fc5d694597f7472c18a04f45e685b0c89f5326` |
| `physics/P02-lab-p02` | Circulation and helicity on two loops | `0eecc1dbadf99602ac76242c70afff85767e192a1f7cf4cbf84b609177a2b1f8` |
| `physics/P03-lab-p03` | A divergence-free projection on a triangle | `9a5715ec1cb6f0e03343025e0cebfbff39ccddd237635f34ed2d0dd351f41276` |
| `physics/P04-lab-p04` | A one-step vorticity threshold | `706a8d146f3bac926eef8887a9bacf5f000855a452da004b450956b061ab2206` |
| `physics/P05-lab-p05` | Head and boundary extrema in a streamtube | `163b012ad6c881d8b93b9748c3a1990692ff1d6fa5f13ff53b90a1d3c1ab7af4` |
| `physics/P06-lab-p06` | Direction of a stationary shock | `85152f80efa8e8006f0e9f6ad5becf2d96efe0abc53c68af57048b0ccf6fc0d5` |
| `physics/P07-lab-p07` | Two-speed fluxes and positivity | `e34a40ffc2b334148eac162e646bc7ea25c026348655b609d7dbeb18a9d794ce` |
| `physics/P08-lab-p08` | Advection and its causal cone | `7eb5e7829ef5c195d24ab8025b77b6b82bd4bab8ad05fa869d614efeced78d59` |
| `physics/P09-lab-p09` | A lake at rest over a step | `8525ecc762535c8c17b6f617a9da54080e547e49bc552c8db4af1b77b2643745` |
| `physics/P10-lab-p10` | Expansion fans and vacuum | `ea36579071e8d41351d852ac4b9e6ea65615fc74392e8c6b4a25cafab0d126f9` |
| `physics/P11-lab-p11` | Heat on a periodic grid | `679530c9c7f92672851417c821c5221b29b6723bee0a32f03462f0728d8fac7d` |
| `physics/P12-lab-p12` | A discrete H theorem for four directions | `2ebdef4dad67d18944bfd57613cd0ac34919b43f661aba0c0c830129964fec71` |
| `physics/P13-lab-p13` | Heat exchange and the Carnot bound | `af9f59b83c101814e707155f5d59a9dd6247c112b48c53e01f6f5d06d117285b` |
| `physics/P14-lab-p14` | Péclet threshold and amplification | `4f7c0cd011cf08bd3f6cafe97e7684bcd661f1fafd89f1e3ce9aa8deba78496f` |
| `physics/P15-lab-p15` | Detailed balance and relative entropy | `d8e1fcdc3874592c14f236b27e84b462860b385ce90e693594a0d2248ab52f8a` |
| `physics/P16-lab-p16` | Area and the Verlet invariant | `2d804c925b31a56d9dc1dc687658606463975fcdf4904118e0d3940882d31582` |
| `physics/P17-lab-p17` | Central forces and swept area | `a904300d1a374811897a2a78da27ce6e088a4d37d2ce12b838cdb71367cd5488` |
| `physics/P18-lab-p18` | Quaternion update for a symmetric top | `069e06bd30e18300a25ceacf0c5d954b7b2451123d190df47b577090127ca802` |
| `physics/P19-lab-p19` | Straight-line constraint and work | `b8e9502e771ac6263703f147f0569afeca019a41449ffa4d4036a82530076e33` |
| `physics/P20-lab-p20` | A Jacobi level and a trapping box | `6ffb957cae352800a097893d5e59ff61c5821cb50d221aec878a0e38faa4c15b` |
| `physics/P21-lab-p21` | Flux and power on a Yee mesh | `82c2113a47b81e384510ca8d34a12e9d9264b3ac01af8f2d5e1d04b6d0a47dfd` |
| `physics/P22-lab-p22` | Magnetic flux through a moving surface | `2360ecf810df5a75639dd9b4a76dad5132ac976d4c11a518bde3ecc77bc5d77c` |
| `physics/P23-lab-p23` | Two-way scattering and power | `631558d37c78fe0caa8554bf5790586df4daf5d9a5f8c27c918ac7bd74177b7b` |
| `physics/P24-lab-p24` | Tellegen’s theorem and nodal balance | `820de9c2fccb6f83967a51b25d268c811479d56bd8e9e2a617129b826620e131` |
| `physics/P25-lab-p25` | Snell refraction and the critical angle | `a2a7eaa51273471eb6ab179ea923a9e02cd583e8ecd1815a21298df229fc61c6` |
| `physics/P26-lab-p26` | Virtual work in a clamped bar | `3f2298e00ae76a0f6bd97be7dd2cdf1ac8dfe45d9bf59891dee24e63593cb266` |
| `physics/P27-lab-p27` | Probability and current at two sites | `9c8e77d98b869b737f1da373cd585fe06340b0951cc614a5bd105767b2ac4be1` |
| `physics/P28-lab-p28` | Amplitude damping with an auxiliary system | `84e48874f38df178edb8a3a23617fdc47683544dcfc22d0e4e84cd8244e5c5b4` |
| `physics/P29-lab-p29` | An open three-site Toda lattice | `3e1eee6ab58c89574522d2ed2cd146cf88587af5ff299f25183f16eb26766f00` |
| `physics/P30-lab-p30` | Impulse at a fluid–structure interface | `e9f2fcabdd86d8982242798568d52e02fa5a16fcc32a0829234f605e9e690965` |
| `selected/@01-lab-m01` | Erdős #231 · Abelian squares | `21c62be124d37fdc44819ea9352067ff44852ad0dedb492bd8eceac5dc231057` |
| `selected/@02-lab-m02` | Erdős #493 · Product minus sum | `9548b7055f373103fbdebee4b69956cc15bfea96fabc6d239a6dd1f2f40c7fdb` |
| `selected/@03-lab-m03` | Erdős #619 · Diameter two | `1e5be0e65d698a98164516737109e1d6f86aa93fb79f14b68f87d84ebea1495c` |
| `selected/@04-lab-m04` | Erdős #645 · Sparse progressions | `4dd0c3b41002914f325df73807380e92295eb5a4af4d1534c358b090b83684de` |
| `selected/@05-lab-m05` | Erdős #674 · xˣ yʸ = zᶻ | `97cfc4319ba676d3c470e3fdba359d260fc65852d034ae66325b45ebc53f98a7` |
| `selected/@06-lab-m06` | Erdős #794 · Harris hypergraph | `53c60862258dd000bd29affaa618058f3c9588f32f33caf87314f2ab66ba747f` |
| `selected/@07-lab-m07` | Erdős #878 (iii) · Prime powers | `401fa5eba0259064d3a2ae367d0019baa28ad77f0205270616dbc0988e8a0ef9` |
| `selected/@08-lab-m08` | Erdős #939 · r = 7, 8 | `1a379476fc789b68e9a509cfae680b2e67f42415a8945a88343ddbd6a6f7f462` |
| `selected/@09-lab-m09` | Erdős #441 · LCM families | `7a76ad11401011a3fb9d76d30487a139b7cdc00535255fceaa652255c5dbfdd6` |
| `selected/@10-lab-m10` | Erdős #150 · Erdős–Nešetřil | `b6413554de0c504c5bc4f52036afc40198267c3235374e2c9b38453c9d3e372e` |
| `selected/@11-lab-m11` | Equational Theories · #677 ⇏ #255 | `9a77f48b881050effbe636c53909e075ea5d4699cfef5f061cdd961e400fe6bf` |
| `selected/@12-lab-m12` | Tao S₆ · Mutually unbiased bases | `ef60903908f6090b3959a100ecc51d22cbafb20509c2d53d1cfc8ec0254ef1f7` |
| `selected/@13-lab-m13` | Tao · Explicit analytic number theory | `fe7463662ad0bde8f0f4c0ffcd31e0e93202087ed06895ea46061f966704c2ba` |
| `selected/@14-lab-m14` | Ben Green #14 · W(3,6) = 32 | `512b55222caa91fab4ac0995a09cf6abb55af61e82d9e632a6058f9eecc73791` |
| `selected/@15-lab-m15` | MathOverflow #75792 · ‖3ⁿ‖ = 3n | `c8dbd2000841ffc2cf42b236af1106af951c8df8cba12eb04fa7f8abd0efc894` |
| `selected/@16-lab-m16` | Lonely Runner · k = 6 | `47155b9028fe4aae8f6c669af3ab74c6289872ce5acc564b28d8775bddddc99d` |
| `selected/@17-lab-m17` | Hadwiger–Nelson · χ ≥ 5  /  Lonely Runner · k = 5 | `f2aa25a6205ce20355aa357e5468330f3bab0b608449216ab61cc8bf4a2e703d` |
| `selected/@18-lab-m18` | Musin · Kissing numbers 12, 24 | `edbc71dd9d7a9c6953d6cc9428c2d8273251567a6b47fb73519e5136fdb9de96` |
| `selected/@19-lab-m19` | Shannon capacity · C₇ | `8896772206301b4f9e24eca8f3f7b51618d4d6fe02a72318720905659dc0ace0` |
| `selected/@20-lab-m20` | Feigenbaum · Universality | `58a895c84367581776908763740184cc84820d2d9e715e4f9baaa77d082d42ee` |
| `selected/@21-lab-m21` | Lorenz · Hyperbolic cones | `a58113c021042598bf56a82c2e61e187efa2c00a2b3e21e4249c5edbeda83b19` |
| `selected/@22-lab-m22` | Barrington · Razborov–Smolensky | `7d93666fd269409bd3cb868589573389ee90aadf069988d61b518c9dfc9e45ef` |
| `selected/@23-lab-m23` | Fermat’s two-square theorem | `7d5c34b38c07780826db770aeeacb8df2d016dd792c7775c4b4ff2721ba07b07` |
| `selected/@24-lab-m24` | Sylvester · Frobenius coin problem | `a9a5db0c8815cf5fe8a0e82343d193db62bd61741e6bad1bb8c50fe7f4341ab3` |
| `selected/@25-lab-m25` | Erdős–Szekeres · Monotone subsequences | `6953227e90a333e400019323bfe7d6b9a53ac25777470ac68ec58ee165ac638d` |
| `selected/@26-lab-m26` | Wilson · Primality | `c20a0c4c3584e65f31bdafda203ec0d91cb2f68a9d802d43a7d362cdb8355cff` |
| `selected/@27-lab-m27` | Pell · Brahmagupta | `e3732ba5d715911522aa200c75d0a0052e01a7b70eae36707867e0d74ac73fa4` |
| `selected/@28-lab-m28` | IMO 1988 · P6 | `1d710c75ba24a649b8b9c076e4bf29b2bdc41d5d58b6e0f5873ac14fc2f64021` |
| `selected/@29-lab-m29` | IMO 1977 · P6 | `94fc1810a64cf9604a4da64495657e2ce34b49fa87846dcd2e6afeeabf4d8924` |
| `selected/@30-lab-m30` | IMO 2001 · P6 | `95fb7ed1698614a496f6113f1978aa72995730895302e0997b65f265532a0fd5` |
