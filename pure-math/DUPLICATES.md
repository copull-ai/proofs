# Sources already in the selected editions

These 13 rows identify exact byte matches by SHA-256. They point to 14 files because two editions carry the same `B51.lean`. Each link opens the original in its own edition, where its existing licence and verification records apply. A topic names the context of a source. The declarations in that source determine its scope.

| Source | Topic | Existing edition | SHA-256 |
| --- | --- | --- | --- |
| R70.lean | Erdős 231, abelian squares | [@01-lab-m01](../selected/@01-lab-m01/proof/R70.lean) | `2374998a3e8f06fa29e479d9861e088e318abfe4f2acb6066fb158ae7e72a4a6` |
| R71.lean | Erdős 493, product minus sum | [@02-lab-m02](../selected/@02-lab-m02/proof/R71.lean) | `ce2301edf3ddaa6ced108b8fc77a960ae8713c6808e64232a35534f94db8f901` |
| B53.lean | Erdős 619, a triangle-free extension on the same vertices | [@03-lab-m03](../selected/@03-lab-m03/proof/B53.lean) | `f3083931083c7b2b5456766b88d0c8ec860c748f135fa0d72faa393a87ea041f` |
| B51.lean | Sparse progressions in Erdős 645 and the W(3, 6) case in Green 14 | [@04-lab-m04](../selected/@04-lab-m04/proof/B51.lean) and [@14-lab-m14](../selected/@14-lab-m14/proof/B51.lean) | `c387832c6ba123f5d070d0bd9826e773e217ac79c23827f6527c275b3667d4a9` |
| C68.lean | Erdős 674, the branch with z² = 4xy | [@05-lab-m05](../selected/@05-lab-m05/proof/C68.lean) | `fbc1565b6123280bfbdaf52a17b1629acc88fc5b7d0edd8ec15261ef4928707e` |
| B56.lean | Erdős 794, the case n = 3 | [@06-lab-m06](../selected/@06-lab-m06/proof/B56.lean) | `52783303422c35e1dba1cfd81b7549a0279f0942ad4bcdd9f0066c6ee5422980` |
| B57.lean | Erdős 878 (iii), coprime candidates | [@07-lab-m07](../selected/@07-lab-m07/proof/B57.lean) | `218043106b9722142fd4feaeaa5c738447c71173745f4efbd7d83d57d872d909` |
| B58.lean | Erdős 939, explicit sums | [@08-lab-m08](../selected/@08-lab-m08/proof/B58.lean) | `a7efaf594ca52cea6fe5be6f80333f22b237c083280a670da846563625577b55` |
| B59.lean | Erdős 939, explicit sums | [@08-lab-m08](../selected/@08-lab-m08/proof/B59.lean) | `c0a97bff002dcf2804273b483e0ccf4c7e4b1bfa1ee6f35b4e49c3b002cb53e9` |
| C66.lean | Erdős 441, a counterexample for LCM families | [@09-lab-m09](../selected/@09-lab-m09/proof/C66.lean) | `b8d32c3a9372023e7b80991ac30fe56040d6ee081e9905482f7738d7fa32967b` |
| B55.lean | Erdős 150, the case m = 1 | [@10-lab-m10](../selected/@10-lab-m10/proof/B55.lean) | `0e15fd2873b2f225c4175a39b2240f8e8102189a27c8eaf102e582e6d775af51` |
| B52.lean | Equation 677 does not imply Equation 255 | [@11-lab-m11](../selected/@11-lab-m11/proof/B52.lean) | `6508d12c5096e3314be572555fa057bdb5f5e19a4e52fdfa199d9734b2f58798` |
| R72.lean | MathOverflow 75792, integer complexity of powers of 3 | [@15-lab-m15](../selected/@15-lab-m15/proof/R72.lean) | `63fd96b047fcb159e76c7bcf6850bd0cd4de1a811200b6cab819e8cff3355dfd` |

The two readings of `B51.lean` have different hypotheses. Among the Erdős 939 files, [E939.lean](proof/E939.lean) adds a separate check on the meaning of coprimality. It is included among the 28 files in this collection. Likewise, [TaoS6MubCore.lean](proof/TaoS6MubCore.lean) formalizes the full 90-vector Brierley–Weigert variety for Tao's `S₆`, whereas [@12-lab-m12](../selected/@12-lab-m12/proof/S57.lean) is a distinct 9-position reduced slab.

For a machine-readable list of the expected digests and their paths, see [selected.sha256](selected.sha256). Run `sha256sum --check --quiet pure-math/selected.sha256` from the repository root.
