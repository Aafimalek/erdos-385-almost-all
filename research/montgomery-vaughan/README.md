# A Lean proof of the mean-value input

The square-root-scale almost-all result for Erdős #385 originally took three
analytic inputs as hypotheses. The theorem
`Erdos385.erdos_385.variants.lb_almost_all_of_theta_and_prime_sums` in
`SqrtTwoInputs.lean` discharges the Montgomery–Vaughan mean-value input.
It still assumes the Chebyshev error bound and the short prime-sum estimate.
It does not prove the pointwise conjecture.

From the repository root, use the pinned Lean 4.36.0 toolchain and run:

```sh
lake exe cache get
lake build +SqrtTwoInputs
```

The proof specializes `Expdb.l2_integral_estimate` to the frequencies
`-log n / (2π)` on the interval `[-T,T]`. For distinct positive integers
at most `N` the logarithms differ by at least `1/N`, so Expdb's universal
coefficient supplies the original `2T + C N` bound. The wrapper is new;
the separated-frequency estimate and its Fourier proof are from Expdb.

## Third-party source

The three Lean modules under `Expdb/` are from the Analytic Number Theory
Exponent Database, at commit
[e5010ca118ad2402771327354fff9ffb4c1e4d74](https://github.com/teorth/expdb/tree/e5010ca118ad2402771327354fff9ffb4c1e4d74).
Their copyright notices are retained. They are distributed under the Apache
License 2.0 included in this directory. Deprecation warnings from the
upstream source do not change its proof terms or axiom audit.
