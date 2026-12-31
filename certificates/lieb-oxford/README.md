# Two screening bounds for the indirect Coulomb energy

For densities bounded by $\rho_0$, the screening certificate gives a
coefficient below $1.448311$ multiplying $N\rho_0^{1/3}$.
For uniform density on its support this factor equals $\int\rho^{4/3}$.
For arbitrary densities the local cloud comparison gives
$(81/80)(4\pi/3)^{1/3}<1.632142$. The optimality statement in
`cloud_optimal` is confined to the specified family.

[`flat_record`](proof/LiebOxfordConstant.lean#L4936) and `univ_record` give the numerical bounds under the
stated field and trigonometric laws. `screening_bound` requires its
three inequalities. The analytic passage to measures and the integral
evaluations are outside the formal proof. The C99 program checks
the finite certificate and samples the cloud inequalities.
The unrestricted sharp Lieb–Oxford constant remains open.

## Files and SHA-256

- [proof/LiebOxfordConstant.lean](proof/LiebOxfordConstant.lean) `79a15c7f1e5cd1efe3ba8fe69a15f13313fb6e7c38e6fef09fdc53a3bab445f4`
- [lieb_oxford_cert.c](lieb_oxford_cert.c) `b29565d8c17e1f4167377a003e4ae907b382c948ae7d3d5ce2045681004fa1fb`
- [proof/scope.json](proof/scope.json) `f3364f8918d89b7531edabd0643f25ae2ba91311d8ed34e81a8b29b71800b845`
- [receipts/originals.json](receipts/originals.json) `06c716d9116d82949a884c6272df424f614bf3ec5b118002e51b51ec2db209dd`

## Verification

Run from the repository root with Lean 4.36.0 on Linux.
The recorded module audit found no axiom dependencies among
1,162 constants, including generated declarations.
The external kernel check covers the dependency closure of all
581 public theorems.

```sh
./scripts/recheck.sh --strict-lexical --elegance certificates/lieb-oxford
cd certificates/lieb-oxford
set -e
check=$(mktemp)
trap 'rm -f "$check"' EXIT
cc -std=c99 -O2 -Wall -Wextra -Werror -pedantic-errors lieb_oxford_cert.c -o "$check" && "$check"
```

[Natsuki Yamaguchi, Copull](https://copull.ai) · [MIT](../../LICENSES/MIT.txt)
