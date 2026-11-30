module

public import Erdos430SurplusWitness

@[expose] public section

namespace Erdos430

/-- A divisor search may stop before any B with B² ≥ n. This executable
form of the exact remainder criterion works for all nonnegative thresholds. -/
theorem add_lt_F_iff_bounded_check (n T B : ℕ) (hB : n ≤ B * B) :
    n + T < F n ↔
      ∃ i : Fin B, (i : ℕ).Prime ∧ 0 < n % (i : ℕ) ∧
        n % (i : ℕ) + T < (i : ℕ) ∧ (i : ℕ) * (i : ℕ) < n ∧
        (i : ℕ) ≤ (n / (i : ℕ)).minFac := by
  rw [add_lt_F_iff_remainder]
  constructor
  · rintro ⟨p, hp, hpos, hr, hsq, hmin⟩
    have hb : p < B := by
      by_contra! h
      exact (not_lt_of_ge ((Nat.mul_le_mul h h).trans' hB)) hsq
    exact ⟨⟨p, hb⟩, hp, hpos, hr, hsq, hmin⟩
  · rintro ⟨p, hp⟩
    exact ⟨p, hp⟩

/-- Executable contribution of one candidate prime to the surplus. -/
def candidateSurplus (n p : ℕ) : ℕ :=
  if p.Prime ∧ 0 < n % p ∧ p * p < n ∧ p ≤ (n / p).minFac
  then p - n % p else 0

/-- The exact surplus is the maximum of the contributions from candidate
primes below any bound B with B² ≥ n. This also covers small n when F n < n:
natural subtraction and an empty maximum both give zero. -/
theorem exact_surplus_eq_sup (n B : ℕ) (hB : n ≤ B * B) :
    F n - n = (Finset.range B).sup (candidateSurplus n) := by
  have hiff (T : ℕ) : T < F n - n ↔ T < (Finset.range B).sup (candidateSurplus n) := by
    rw [Finset.lt_sup_iff]
    have h := add_lt_F_iff_bounded_check n T B hB
    constructor
    · intro ht
      obtain ⟨p, hp, hpos, hslack, hsq, hmin⟩ := h.mp (by omega)
      refine ⟨p, Finset.mem_range.mpr p.isLt, ?_⟩
      rw [candidateSurplus, ite_eq_left ⟨hp, hpos, hsq, hmin⟩]
      omega
    · rintro ⟨p, hb, hlt⟩
      rw [candidateSurplus] at hlt
      split at hlt
      · next hg =>
          obtain ⟨hp, hpos, hsq, hmin⟩ := hg
          have hsl : n % p + T < p := by omega
          have ht := h.mpr ⟨⟨p, Finset.mem_range.mp hb⟩, hp, hpos, hsl, hsq, hmin⟩
          omega
      · omega
  refine le_antisymm ?_ ?_
  · exact le_of_not_gt fun h => (lt_irrefl _) ((hiff _).mp h)
  · exact le_of_not_gt fun h => (lt_irrefl _) ((hiff _).mpr h)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
/-- A finite exception to positivity, not to eventual positivity. -/
theorem F_eq_self_267680 : F 267680 = 267680 := by
  refine le_antisymm (le_of_not_gt ?_) (le_F_of_even (by decide) (by decide))
  rw [← Nat.add_zero 267680, add_lt_F_iff_bounded_check 267680 0 518 (by decide)]
  decide +kernel

/-- A witness using three prime factors: 275 = 5 × 5 × 11. -/
theorem F_278_eq : F 278 = 280 := by
  have hl : 278 + 1 < F 278 := by
    rw [add_lt_F_iff_bounded_check 278 1 17 (by decide)]
    exact ⟨⟨5, by decide⟩, by decide +kernel⟩
  have hu : ¬ 278 + 2 < F 278 := by
    rw [add_lt_F_iff_bounded_check 278 2 17 (by decide)]
    decide +kernel
  omega

/-- At 278 the unique witness prime is 5, but the associated quotient 55
is composite. Thus restricting to semiprimes would miss a genuine witness. -/
theorem no_semiprime_witness_278 :
    ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p * q < 278 ∧ 278 < p * q + p := by
  rintro ⟨p, q, hp, hq, hl, hn, hsur⟩
  have hsq : p * p < 278 := (Nat.mul_le_mul_left p hl).trans_lt hn
  have hb : p < 17 := by
    by_contra! h
    have hg := Nat.mul_le_mul h h
    omega
  have hqeq : 278 / p = q := by
    apply Nat.div_eq_of_lt_le <;> nlinarith
  have checker : ∀ i : Fin 17, (i : ℕ).Prime → ¬ (278 / (i : ℕ)).Prime ∨
      278 % (i : ℕ) = 0 ∨ (278 / (i : ℕ)) < (i : ℕ) := by decide +kernel
  have he : 278 % p + p * q = 278 := by
    rw [← hqeq]
    exact Nat.mod_add_div _ _
  rcases checker ⟨p, hb⟩ hp with h | h | h
  · exact h (hqeq ▸ hq)
  · change 278 % p = 0 at h
    omega
  · change 278 / p < p at h
    omega

end Erdos430

#print axioms Erdos430.add_lt_F_iff_bounded_check
#print axioms Erdos430.F_eq_self_267680
#print axioms Erdos430.F_278_eq
#print axioms Erdos430.no_semiprime_witness_278

#print axioms Erdos430.exact_surplus_eq_sup
