# Square-root scale for almost all integers: one remaining input

`SqrtOneInput.lean` composes the checked two-input theorem with the strong prime
number theorem, leaving only `Erdos430Sqrt.PrimeHighBandHyp`. The conclusion
remains a density-zero bound for exceptions, not a pointwise solution to
Erdős #385 or #430.

`PrimeAbel.lean` supplies a quantitative Abel summation estimate, and
`PrimeBandReduction.lean` applies it to the exact integer interval of the
Erdős prime polynomial. The lower band
`(log Y)^3 ≤ |w| ≤ (log Y)^6` follows from the strong prime number theorem.
The unformalized input is the bound of size `O((log Y)^-4)` for
`(log Y)^6 < |w| ≤ (log Y)^2 / θs ε Y`.

For a contour-integral approach, the same conclusion is also available as
`lb_almost_all_of_mangoldt_high_band`. It suffices to bound every normalized
prefix sum of `Λ(n) n^(-1-it)` on the relevant half-open interval by
`O((log a)^-3)`, where `a` is the left endpoint and `t = 2πw`. Lean checks
that deleting prime powers costs at most `(ψ(x) - θ(x))/a`; a second
partial summation with the weight `1 / log x` gains a factor of log.
The prefix bound itself is not proved here.

## Reproduce

From the repository root (Lean via the pinned `lean-toolchain`, Python 3.12+
and network access to GitHub needed):

```sh
lake build +SqrtTwoInputs +ThetaFromStrongPsi
lake env python3 research/strong-pnt/check.py
```

The script downloads and checksum-checks the two pinned upstream archives,
builds the local Abel reduction and the import closure of `StrongPNT`
against the repository's pinned Mathlib, then checks the local theorem and asserts its exact axiom list. It writes
upstream build artifacts to a temporary directory, not the repository.
The final declaration uses only `propext`, `Classical.choice`, and `Quot.sound`.

## Prior work

- [PrimeNumberTheoremAnd, pinned StrongPNT source](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd/blob/471f10c8164d59ed782680c5cd5d884e632e43c9/PrimeNumberTheoremAnd/StrongPNT.lean), Apache-2.0.
- [Lean Architect, pinned dependency](https://github.com/YaelDillies/lean-architect/tree/b471dd8ff6d67365584217c059b8cd138b555ab6).
- The preceding [Expdb mean-value integration](../montgomery-vaughan).
