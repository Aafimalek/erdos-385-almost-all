module

public import Mathlib

/-!
# Erdős Problem 385: the `√n` lower bound for almost all `n`, from three classical inputs

Let `F n` be the largest value of `m + p(m)` over composite `m < n`, where `p(m)` is the least
prime factor of `m`. Trivially `F n < n + √n`. Erdős, Eggleton and Selfridge wrote that perhaps
always `F n ≥ n + (1 - o(1)) √n` ([erdosproblems.com/385](https://www.erdosproblems.com/385)).
That question is open.

`Erdos385.erdos_385.variants.lb_almost_all_of_classical` states that the lower bound holds for
almost all `n`: for every `ε > 0` the integers `n` with `F n < n + (1 - ε) √n` have natural
density zero. It is **conditional**: it takes as hypotheses three classical results of analytic
number theory that are not in Mathlib.

* `hMV`, the mean value theorem for Dirichlet polynomials of Montgomery and Vaughan
  (J. London Math. Soc. (2) 8 (1974), 73–82), in the weak form
  `∫_{-T}^{T} |∑_{n ≤ N} b_n n^{-it}|² dt ≤ (2T + C N) ∑ |b_n|²`.
* `hθ`, the prime number theorem with error `|θ(x) - x| ≤ C x / (log x)^10` for `x ≥ 2`, where
  `θ` is Chebyshev's function. It follows from the de la Vallée Poussin error term.
* `hPS`, a bound `|∑_{P₁ ≤ p ≤ P₂} p^{-1-it}| ≤ C (1 / (|t| log Y) + (log Y)^{-5})` for
  `√Y / 4 ≤ P₁`, `P₂ ≤ 4 √Y` and `1 ≤ |t| ≤ Y²`, with `Y ≥ Y₀`. It follows from the
  Vinogradov–Korobov zero-free region through the truncated explicit formula; the accompanying
  note derives it in that way (Lemma 8), with `exp(-c (log Y)^{1/3} (log log Y)^{-1/3})` in place
  of `(log Y)^{-5}`.

Everything else in the deduction is checked by Lean. The definitions `Nat.Composite`,
`Set.partialDensity`, `Set.HasDensity` and `Erdos385.F` are copied verbatim from the Formal
Conjectures repository (google-deepmind/formal-conjectures).
-/

@[expose] public section

open Filter
open scoped Topology

/-- A natural number is composite if it is greater than one and not prime. (Copied verbatim from
`FormalConjecturesForMathlib/Data/Nat/Prime/Composite.lean`.) -/
abbrev Nat.Composite (n : ℕ) : Prop := 1 < n ∧ ¬n.Prime

namespace Set

/--
Given a set `S` and an element `b` in an order `β`, where all intervals bounded above are finite,
the partial density of `S` (relative to a set `A`) is the proportion of elements in
`{x ∈ A | x < b}` that lie in `S ∩ A`. (Copied verbatim from
`FormalConjecturesForMathlib/Data/Set/Density.lean`.)
-/
@[inline]
noncomputable abbrev partialDensity {β : Type*} [Preorder β] [LocallyFiniteOrderBot β]
    (S : Set β) (A : Set β := Set.univ) (b : β) : ℝ :=
  ((S ∩ A) ∩ Iio b).ncard / (A ∩ Iio b).ncard

/--
A set `S` has density `α` (relative to a set `A`) if the partial densities of `S` tend to `α`.
For `β = ℕ` and `A = univ` this is natural density. (Copied verbatim from
`FormalConjecturesForMathlib/Data/Set/Density.lean`.)
-/
def HasDensity {β : Type*} [Preorder β] [LocallyFiniteOrderBot β]
    (S : Set β) (α : ℝ) (A : Set β := Set.univ) : Prop :=
  Tendsto (fun (b : β) => S.partialDensity A b) atTop (𝓝 α)

end Set

namespace Erdos385

/-- Let $F(n) := \max\{m + p(m) \mid m < n \textrm{ composite}\}$ where $p(m)$ is the least
prime divisor of $m$ (and `F n = 0` when there is no composite `m < n`). (Copied verbatim from
`FormalConjectures/ErdosProblems/385.lean`.) -/
noncomputable def F (n : ℕ) : ℕ := sSup {m + m.minFac | (m < n) (_ : m.Composite)}

/-- For every $\varepsilon > 0$, the integers $n$ with $F(n) < n + (1 - \varepsilon)\sqrt n$ have
natural density zero, assuming the three classical results `hMV`, `hθ` and `hPS` described in the
module documentation. -/
theorem erdos_385.variants.lb_almost_all_of_classical
    (hMV : ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) (b : ℕ → ℂ) (T : ℝ), 0 ≤ T →
      ∫ t in -T..T, ‖∑ n ∈ Finset.Icc 1 N,
          b n * Complex.exp (-(((t * Real.log n : ℝ) : ℂ) * Complex.I))‖ ^ 2 ≤
        (2 * T + C * N) * ∑ n ∈ Finset.Icc 1 N, ‖b n‖ ^ 2)
    (hθ : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 2 ≤ x →
      |Chebyshev.theta x - x| ≤ C * x / Real.log x ^ 10)
    (hPS : ∃ C Y₀ : ℝ, ∀ Y : ℝ, Y₀ ≤ Y → ∀ P₁ P₂ : ℝ, √Y / 4 ≤ P₁ →
      P₂ ≤ 4 * √Y → ∀ t : ℝ, 1 ≤ |t| → |t| ≤ Y ^ 2 →
        ‖∑ p ∈ (Finset.Icc ⌈P₁⌉₊ ⌊P₂⌋₊).filter Nat.Prime,
            (p : ℂ)⁻¹ * Complex.exp (-(((t * Real.log p : ℝ) : ℂ) * Complex.I))‖ ≤
          C * (1 / (|t| * Real.log Y) + 1 / Real.log Y ^ 5))
    (ε : ℝ) (hε : 0 < ε) :
    {n : ℕ | (F n : ℝ) < n + (1 - ε) * √n}.HasDensity 0 := by
  sorry

end Erdos385
