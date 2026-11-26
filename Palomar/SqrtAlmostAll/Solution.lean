module

public import Mathlib
public import Erdos430Sqrt.Final

/-!
# Proof for `Palomar.SqrtAlmostAll.Challenge`

The definitions are repeated verbatim. The theorem follows from `Erdos430Sqrt.sqrt_almost_all`.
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

theorem F_eq (n : ℕ) : F n = Erdos430.F n := by
  unfold F Erdos430.F Erdos430.values
  congr 1
  ext x
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨m, hm, hc, rfl⟩; exact ⟨m, hm, hc.1, hc.2, rfl⟩
  · rintro ⟨m, hm, h1, h2, rfl⟩; exact ⟨m, hm, ⟨h1, h2⟩, rfl⟩

theorem partialDensity_eq (S : Set ℕ) [DecidablePred (· ∈ S)] (b : ℕ) :
    S.partialDensity Set.univ b = (((Finset.range b).filter (· ∈ S)).card : ℝ) / b := by
  unfold Set.partialDensity
  have h1 : (Set.univ ∩ Set.Iio b : Set ℕ).ncard = b := by
    rw [Set.univ_inter, ← Finset.coe_range, Set.ncard_coe_finset, Finset.card_range]
  have h2 : ((S ∩ Set.univ) ∩ Set.Iio b : Set ℕ) = ↑((Finset.range b).filter (· ∈ S)) := by
    ext n; simp [and_comm]
  rw [h1, h2, Set.ncard_coe_finset]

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
  unfold Set.HasDensity
  refine (Erdos430Sqrt.sqrt_almost_all hMV hθ hPS hε).congr (fun b => ?_)
  rw [partialDensity_eq]
  simp only [Erdos430Sqrt.badBelow, Set.mem_ofPred_eq, F_eq]

end Erdos385

#print axioms Erdos385.erdos_385.variants.lb_almost_all_of_classical
