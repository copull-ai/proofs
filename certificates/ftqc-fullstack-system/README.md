# Fault-tolerant syndrome scheduling, hook bounds and resource worksheets

[`FtqcFullstackSystemCore.lean`](proof/FtqcFullstackSystemCore.lean) and
[`ftqc_fullstack_cert.c`](c99/ftqc_fullstack_cert.c) formalize deterministic
syndrome readout, conflict-free parallel gate scheduling, flag-witness hook
separation and exact rational resource accounting for fault-tolerant quantum
computation workloads.

## Reproduce the checks

```sh
d=$(mktemp -d)
cc -std=c99 -O2 -Wall -Wextra -Werror -pedantic-errors \
  certificates/ftqc-fullstack-system/c99/ftqc_fullstack_cert.c -o "$d/ftqc"
"$d/ftqc" < certificates/ftqc-fullstack-system/examples/520-104-20.ftc
./scripts/recheck.sh --strict-lexical --elegance certificates/ftqc-fullstack-system
```

`FtqcFullstackSystemCore.lean` and `ftqc_fullstack_cert.c` carry
[`LicenseRef-NatsukiYamaguchi-Academic-NC-1.0`](../../LICENSES/LicenseRef-NatsukiYamaguchi-Academic-NC-1.0.txt).
The extracted scalar slice and worksheet fixture carry [MIT](../../LICENSES/MIT.txt).

Natsuki Yamaguchi · [Copull](https://copull.ai) · [Proof repository](https://github.com/copull-ai/proofs)
