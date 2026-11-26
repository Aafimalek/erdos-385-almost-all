module

public import Mathlib
public import Erdos430Density

/-!
# Proofs for `Palomar.AlmostAll.Challenge`

The definitions are repeated verbatim. The theorems follow from `Erdos430.density_F_le_add` and
`Erdos430.density_F_le_add_of_tendsto`.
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

theorem erdos_385.variants.almost_all (T : ℕ) : {n : ℕ | F n ≤ n + T}.HasDensity 0 := by
  unfold Set.HasDensity
  refine (Erdos430.density_F_le_add T).congr (fun b => ?_)
  rw [partialDensity_eq]
  simp only [Set.mem_ofPred_eq, F_eq]

theorem almost_all_of_tendsto_div_log (T : ℕ → ℕ)
    (hT : Tendsto (fun X : ℕ => (T X : ℝ) / Real.log X) atTop (𝓝 0)) :
    Tendsto (fun X : ℕ => (((Finset.range X).filter fun n => F n ≤ n + T X).card : ℝ) / X)
      atTop (𝓝 0) := by
  simpa only [F_eq] using Erdos430.density_F_le_add_of_tendsto T hT

end Erdos385

#print axioms Erdos385.erdos_385.variants.almost_all
#print axioms Erdos385.almost_all_of_tendsto_div_log
