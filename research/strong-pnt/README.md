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

## Checked contour preparation

`PerronRamp.lean` writes a linear smoothing cutoff as the difference of two
triangular weights used in integrated Perron inversion. At ramp width
`(log a)^(-6)`, replacing the exact Mangoldt interval sum by the difference
of smoothed endpoint sums costs at most `12 / (log a)^5` for sufficiently
large `a`, uniformly in frequency and in `a ≤ b ≤ 2a`. The two-endpoint
kernel has a removable singularity at zero. Lean checks its extension
is analytic off −1 and that its norm has a quadratic decay bound with
explicit endpoint and ramp-width factors.

`PerronInversion.lean` now checks the normalized vertical integral of
this kernel against each Dirichlet monomial `y^(-s)` on every positive
vertical line. It equals exactly the difference of the two ramp cutoffs,
including when an endpoint ratio is one. The unit-ratio case follows
from dominated convergence and the pinned integrated Perron formula.
`PerronDirichlet.lean` checks absolute-integrability conditions for
the full Dirichlet series and exchanges its sum with the integral.
Its final theorem identifies the normalized integral of the kernel times
`-ζ'/ζ(1+it+s)` on any positive vertical line with the difference of the
two finite smoothed von Mangoldt prefixes. The contour estimate that
would give higher-frequency cancellation remains open.

`ZetaDisk.lean` checks a bound for the logarithmic derivative of zeta
on a horizontal segment from `1−η` to `1+3η`, provided the disk about
`1+η+it` of radius `3η` has no zeros. The explicit bound is
`144 M / η`, where `M` bounds `log(7+2|t|)+log(1+1/η)`.
The reciprocal estimate at the disk center follows from the Möbius
Dirichlet series and the integral test. The disk's nonvanishing is
a hypothesis here; the required uniform zero-free region is not
formalized by this file. The same file checks a uniform bound
`1/σ + C` on the entire right line `1+σ+it` for sufficiently small
positive `σ`, using the residue at one and absolute convergence.

`PerronTails.lean` verifies an explicit error bound for truncating the
right-line integral. With `σ=1/log a`, ramp width `(log a)^(-3)`,
and height `H≥(log a)^7`, the error is at most
`60 exp(1)/(log a)^3` for sufficiently large `a`, uniformly on the
dyadic endpoint interval and in the shift.

`PerronRectangle.lean` verifies the finite contour shift, including the
left and both horizontal integrals, and combines it with the truncation
bound. Its strongest estimate needs zeta nonvanishing in an enlarged
box; it proves the required bound for the logarithmic derivative on the
contour from that hypothesis, rather than assuming both separately.
`PerronFixedStrip.lean` instantiates the contour parameters and undoes the
smoothing. `SqrtFixedStrip.lean` checks the exact frequency cap and composes
the estimates into `lb_almost_all_of_fixed_strip`. The sole remaining
nonstandard mathematical premise is zeta nonvanishing for
`Re(s) ≥ 63/64` at all sufficiently large `|Im(s)|`. This module
does not prove that premise or the original all-large-integers claims.

The direct Abel estimate also covers the intermediate frequencies through
`|2πw| = (log a)^7`, using the existing Chebyshev error. The theorem
`lb_almost_all_of_upper_mangoldt` combines these estimates: only the
Mangoldt prefixes strictly above that cutoff are now needed for the
near-square-root almost-all result.

## Reproduce

From the repository root (Lean via the pinned `lean-toolchain`, Python 3.12+
and network access to GitHub needed):

```sh
lake build +SqrtTwoInputs +ThetaFromStrongPsi
lake env python3 research/strong-pnt/check.py
```

The script downloads and checksum-checks the two pinned upstream archives,
builds the local Abel reduction and the pinned import closures of
`PerronFormula` and `StrongPNT` against the repository's pinned Mathlib,
then checks the local theorems and asserts their exact axiom lists. It writes
upstream build artifacts to a temporary directory, not the repository.
The final declaration uses only `propext`, `Classical.choice`, and `Quot.sound`.

## Prior work

- [PrimeNumberTheoremAnd, pinned StrongPNT source](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd/blob/471f10c8164d59ed782680c5cd5d884e632e43c9/PrimeNumberTheoremAnd/StrongPNT.lean), Apache-2.0.
- [Lean Architect, pinned dependency](https://github.com/YaelDillies/lean-architect/tree/b471dd8ff6d67365584217c059b8cd138b555ab6).
- The preceding [Expdb mean-value integration](../montgomery-vaughan).

## Related written results

- [Aafi Khan Malek's November 26, 2026 research note and code](https://github.com/Aafimalek/novel-discoveries/commit/70fdb3062075ed8b6abebfa6263b8bb992525645) already included a written sharp leading-constant result for almost all integers for #385. The standalone Lean project records the [publication chronology](https://github.com/Aafimalek/erdos-385-almost-all/commit/0cd6e90926c005c2f06c361cd1b68a39ca1ad490) separately from its formal theorem status.
- [Meng Tong, *Erdős Problems #385 and #463 for Almost All Integers*, December 1, 2026](https://hexagonmath.org/pdf/2611.01517v1#page=2), Theorem 1.1(1), gives the same sharp leading term for #385 with a stronger moving margin: the coefficient is $1-(\log n)^{-\kappa}$ for each fixed `κ > 0`, for sufficiently large `n` outside `O(N / (log N)^A)` exceptions up to `N` for each fixed `A > 0`. Lemma 2.3 uses the Matomäki–Radziwiłł–Tao von Mangoldt cancellation estimate. This is a written result, not the Lean discharge of the high-band hypothesis here.

## Separate pointwise criterion

[Erdos430SurplusWitness.lean](../../Erdos430SurplusWitness.lean) also checks
that a single failure at a smaller positive square-root coefficient
forces a block of failures at a larger coefficient. An $o(\sqrt{N})$
exception count at any fixed positive coefficient at most 1 would
therefore imply #385(i), #385(ii), and #430. Neither the density-zero
result nor the written $O(N/(\log N)^A)$ bound proves this premise.
