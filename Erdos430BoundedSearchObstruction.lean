module

public import Erdos430
public import Mathlib.NumberTheory.LSeries.PrimesInAP
public import Mathlib.Data.Nat.Factorial.Basic

/-!
# Bounded witness searches for Erdős 385(i) / 430

Dirichlet's theorem gives arbitrarily large targets at which a search bounded
either by the gap or by the least prime factor misses every witness. These
targets are not asserted to be counterexamples: larger witnesses may exist.
-/

@[expose] public section

namespace Erdos430

/-- Every positive modulus has arbitrarily large multiples with prime predecessor. -/
theorem exists_gt_dvd_and_prime_pred (M N : ℕ) (hM : M ≠ 0) :
    ∃ n > N, M ∣ n ∧ (n - 1).Prime := by
  have hc : IsCoprime (-1 : ℤ) (M : ℤ) := ⟨-1, 0, by ring⟩
  obtain ⟨p, hpN, hp, heq⟩ := Nat.forall_exists_prime_gt_and_zmodEq N hM hc
  have hd := Int.modEq_iff_dvd.mp heq.symm
  have hcast : (M : ℤ) ∣ ((p + 1 : ℕ) : ℤ) := by
    push_cast
    simpa only [sub_neg_eq_add] using hd
  exact ⟨p + 1, by omega, by exact_mod_cast hcast, by simpa using hp⟩

/-- If a target is divisible by the factorial of the gap cutoff and its predecessor
is prime, no composite below it at distance at most that cutoff beats the target. -/
theorem add_minFac_le_of_factorial_dvd_of_small_gap {B n m : ℕ}
    (hd : B.factorial ∣ n) (hp : (n - 1).Prime) (hmn : m < n) (hm : 1 < m)
    (hnp : ¬ m.Prime) (hgap : n - m ≤ B) : m + m.minFac ≤ n := by
  have hg : 1 < n - m := by
    by_contra! h
    have he : m = n - 1 := by omega
    exact hnp (he ▸ hp)
  have hdn : n - m ∣ n := (Nat.dvd_factorial (by omega) hgap).trans hd
  have hdm : n - m ∣ m := by
    have he : n - (n - m) = m := by omega
    have hh := Nat.dvd_sub hdn (dvd_refl (n - m))
    rw [he] at hh
    exact hh
  have hl := Nat.minFac_le_of_dvd hg hdm
  omega

/-- No fixed bound on the gap or least prime factor suffices for witness search:
arbitrarily large targets with prime predecessor force both quantities to exceed
the chosen bound for *every* composite witness (if one exists). -/
theorem exists_gt_all_witnesses_large (B N : ℕ) :
    ∃ n > N, (n - 1).Prime ∧
      ∀ m, m < n → 1 < m → ¬ m.Prime → n < m + m.minFac →
        B < n - m ∧ B < m.minFac := by
  obtain ⟨n, hn, hd, hp⟩ := exists_gt_dvd_and_prime_pred B.factorial N
    (Nat.factorial_ne_zero _)
  refine ⟨n, hn, hp, fun m hmn hm hnp hw => ?_⟩
  have hgap : B < n - m := by
    by_contra! h
    exact (not_lt_of_ge (add_minFac_le_of_factorial_dvd_of_small_gap hd hp hmn hm hnp h)) hw
  exact ⟨hgap, by omega⟩

end Erdos430

#print axioms Erdos430.exists_gt_dvd_and_prime_pred
#print axioms Erdos430.add_minFac_le_of_factorial_dvd_of_small_gap
#print axioms Erdos430.exists_gt_all_witnesses_large
