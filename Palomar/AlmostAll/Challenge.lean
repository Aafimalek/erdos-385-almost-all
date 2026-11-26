module

public import Mathlib

/-!
# Erdős Problem 385 for almost all `n`

Let `F n` be the largest value of `m + p(m)` over composite `m < n`, where `p(m)` is the least
prime factor of `m`. Erdős, Eggleton and Selfridge asked whether `F n > n` for all sufficiently
large `n`, and whether `F n - n → ∞` ([erdosproblems.com/385](https://www.erdosproblems.com/385);
Problem 430 is equivalent to the first question). Both questions are open.

This file states that both have a positive answer for almost all `n`:

* `Erdos385.erdos_385.variants.almost_all`: for every fixed `T`, the integers `n` with
  `F n ≤ n + T` have natural density zero.
* `Erdos385.almost_all_of_tendsto_div_log`: the threshold may grow with the range. If
  `T(X) / log X → 0`, then at most `o(X)` integers `n < X` satisfy `F n ≤ n + T(X)`.

The definitions `Nat.Composite`, `Set.partialDensity`, `Set.HasDensity` and `Erdos385.F` are
copied verbatim from the Formal Conjectures repository (google-deepmind/formal-conjectures), so
that the first statement can be added there as a variant of Erdős Problem 385 and linked to this
proof.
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

/-- For every fixed $T$, the integers $n$ with $F(n) \le n + T$ have natural density zero. So
$F(n) > n$ and $F(n) - n \to \infty$ hold outside a set of density zero. -/
theorem erdos_385.variants.almost_all (T : ℕ) : {n : ℕ | F n ≤ n + T}.HasDensity 0 := by
  sorry

/-- If $T(X) / \log X \to 0$, then $F(n) \le n + T(X)$ for only $o(X)$ integers $n < X$. -/
theorem almost_all_of_tendsto_div_log (T : ℕ → ℕ)
    (hT : Tendsto (fun X : ℕ => (T X : ℝ) / Real.log X) atTop (𝓝 0)) :
    Tendsto (fun X : ℕ => (((Finset.range X).filter fun n => F n ≤ n + T X).card : ℝ) / X)
      atTop (𝓝 0) := by
  sorry

end Erdos385
