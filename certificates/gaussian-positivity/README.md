# Finite Gaussian moment matrices and a bounded energy observer

For coefficient rows `a` and `b`, write the energy of their difference as
$G(a,a)+G(b,b)-2G(a,b)$. The proof uses an equality of sums so that the
coefficients can live in an algebra with no subtraction. The
[Hermite factorization](proof/GaussianKernelPositivityCore.lean#L277)
expresses the form in modes. Under the algebraic hypotheses in the file,
[zero energy is equivalent](proof/GaussianKernelPositivityCore.lean#L451)
to equality of the first $n$ coefficients. For the finite Taylor expansion
at signed nodes, the [strictness result](proof/GaussianKernelPositivityCore.lean#L1178)
requires separated nodes and $n \leq m+1$. The
[zero readout](proof/GaussianKernelPositivityCore.lean#L1192)
specializes this test to natural numbers. These are finite statements.
Applying them to an analytic limit would require a separate argument.

## Read the word state

The [observer](proof/GaussianKernelPositivityCore.lean#L660) receives
four unsigned 64-bit words. Its effective weight is the natural number
$w+1$, even when $w$ is the largest word. It returns

$$\min\left(2^{32},\,s+(w+1)|a-b|^2\right).$$

The [trajectory theorem](proof/GaussianKernelPositivityCore.lean#L775)
covers arbitrary initial words and every finite prefix. Values below the
limit are exact. The extra value $2^{32}$ stands for every total at or above
that limit and remains there on subsequent updates. In particular, adding
a zero difference preserves any state below the limit for every weight.
This distinguishes $2^{32}+1$ possible readings, which need 33 bits.
The C interface uses one 64-bit word per input and output.

## Reproduce the checks

From the repository root, build both translation units and run the
resulting program with no arguments to obtain a JSON report.

```sh
cd certificates/gaussian-positivity/c99
cc -std=c99 -O2 -Wall -Wextra -Werror -pedantic-errors \
  gaussian_kernel_scalar.c gaussian_kernel_cert.c -o /tmp/gaussian-check
/tmp/gaussian-check
/tmp/gaussian-check --step 5 2 12 7
/tmp/gaussian-check --step 4294967295 0 1 0
```

The two individual readings are `80` and `4294967296`. The
[generated function](c99/gaussian_kernel_scalar.c) performs the update.
The [checking program](c99/gaussian_kernel_cert.c) also computes an
independent reference value using division before multiplication.

The default report includes 121 Gram entries through degree 10, 684,288
word updates and two searches over the 19,487,170 nonzero integer vectors
in $[-5,5]^7$. On nodes $-3,\ldots,3$ the minima are 63 and 720 for the
two weight lists in the report. The finite difference vector
$(1,-6,15,-20,15,-6,1)$ annihilates all powers through degree five.
It shows why six moments do not suffice on these seven nodes.

`--cnf` encodes the search for a nonzero signed three-term row of
nonpositive energy, with each signed coefficient represented by two
bits giving their difference. `--control-cnf` changes the fourth moment
from three to one and admits a witness. The [Lean record](receipts/originals.json)
covers the mathematical statements and word function. The finite
searches, argument parsing and C compilation are separate checks.

The Lean source and checking program use the
[academic non-commercial license](../../LICENSES/LicenseRef-NatsukiYamaguchi-Academic-NC-1.0.txt).
The generated scalar file carries its own [MIT notice](../../LICENSES/MIT.txt).
