# Sources already in the selected editions

These 13 rows identify exact byte matches by SHA-256. They point to 14 files because two editions carry the same `B51.lean`. Each link opens the original in its own edition, where its existing licence and verification records apply. A topic names the context of a source. The declarations in that source determine its scope.

| Source | Topic | Existing edition | SHA-256 |
| --- | --- | --- | --- |
| R70.lean | Erdős 231, abelian squares | [@01-lab-m01](../selected/@01-lab-m01/proof/R70.lean) | `018f7f05b293f117b21cf85f91276e4510f9e8e7a709420ce095b67d0c694925` |
| R71.lean | Erdős 493, product minus sum | [@02-lab-m02](../selected/@02-lab-m02/proof/R71.lean) | `a0104fb5411c49d18d61f6d7d2fb992d41178b9c358cab7fe323ee68864a45ca` |
| B53.lean | Erdős 619, a triangle-free extension on the same vertices | [@03-lab-m03](../selected/@03-lab-m03/proof/B53.lean) | `a66731549b0acf4b2a4bf3eec86d029e673b35b32f95e52614bc628cba444c96` |
| B51.lean | Sparse progressions in Erdős 645 and the W(3, 6) case in Green 14 | [@04-lab-m04](../selected/@04-lab-m04/proof/B51.lean) and [@14-lab-m14](../selected/@14-lab-m14/proof/B51.lean) | `2d18a262d9982c71279233fb5a9ce367aca543c907f5f6038559526c4125d89e` |
| C68.lean | Erdős 674, the branch with z² = 4xy | [@05-lab-m05](../selected/@05-lab-m05/proof/C68.lean) | `720bc2b95cafb19860f15e132a87843990f0ebb0851a8370ba0b29163770cd8a` |
| B56.lean | Erdős 794, the case n = 3 | [@06-lab-m06](../selected/@06-lab-m06/proof/B56.lean) | `1b5bdb68a18d71d337f18ef4f2f9345e7e3ec04bded27f6e74a242ffe68127fb` |
| B57.lean | Erdős 878 (iii), coprime candidates | [@07-lab-m07](../selected/@07-lab-m07/proof/B57.lean) | `3e4ffa0800635d8fb103715baca8f725ddc931ff8c3ca60694525ea4743e0c87` |
| B58.lean | Erdős 939, explicit sums | [@08-lab-m08](../selected/@08-lab-m08/proof/B58.lean) | `d6a7d3a33cb81f2b7e2c7d3ebcad9b671a3306df885241d8a927c4b31539580d` |
| B59.lean | Erdős 939, explicit sums | [@08-lab-m08](../selected/@08-lab-m08/proof/B59.lean) | `28e4161c66ec550ef3ec287de9ecdd5e712fb2a2b5ae74b27abe6643e32199af` |
| C66.lean | Erdős 441, a counterexample for LCM families | [@09-lab-m09](../selected/@09-lab-m09/proof/C66.lean) | `71243d95c48236ad4bfe3eee4e921c41bbd8e424d67f7c69ffbb438e7fb2f96d` |
| B55.lean | Erdős 150, the case m = 1 | [@10-lab-m10](../selected/@10-lab-m10/proof/B55.lean) | `63f9a277eb9735895d4274970abf3a55565f2eea2cf2b13f298272de3ed6c2d2` |
| B52.lean | Equation 677 does not imply Equation 255 | [@11-lab-m11](../selected/@11-lab-m11/proof/B52.lean) | `5e2ea6e1718cd5900b8c02bdcab6b720c3dbf4b777e772de34edf3f5c07634c4` |
| R72.lean | MathOverflow 75792, integer complexity of powers of 3 | [@15-lab-m15](../selected/@15-lab-m15/proof/R72.lean) | `5f617c833f7e6dfff10e6f3cfeb548577796e7c1118d8dd853d46fc713dfc59c` |

The two readings of `B51.lean` have different hypotheses. Among the Erdős 939 files, [E939.lean](proof/E939.lean) adds a separate check on the meaning of coprimality. It is included among the 29 files in this collection. Likewise, [TaoS6MubCore.lean](proof/TaoS6MubCore.lean) formalizes the full 90-vector Brierley–Weigert variety for Tao's `S₆`, whereas [@12-lab-m12](../selected/@12-lab-m12/proof/S57.lean) is a distinct 9-position reduced slab.

For a machine-readable list of the expected digests and their paths, see [selected.sha256](selected.sha256). Run `sha256sum --check --quiet pure-math/selected.sha256` from the repository root.
