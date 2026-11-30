module

public import Erdos430
public import Mathlib.NumberTheory.Primorial

@[expose] public section

namespace Erdos430

/-- A residue supplies a witness from `p` if it is not a multiple of `p`
and its quotient by `p` is coprime to all the primes less than `p`. -/
def residueWitness (p r : ℕ) : Bool :=
  (r % p != 0) && (Nat.gcd (r / p) (primorial (p - 1)) == 1)

private theorem quotient_mod_primorial (n M p : ℕ)
    (h : p * primorial (p - 1) ∣ M) :
    ((n % M) / p) % primorial (p - 1) = (n / p) % primorial (p - 1) := by
  rw [← Nat.mod_mul_right_div_self (n % M), Nat.mod_mod_of_dvd _ h,
    Nat.mod_mul_right_div_self]

private theorem le_minFac_of_gcd_primorial_eq_one {p a : ℕ} (ha : 2 ≤ a)
    (h : Nat.gcd a (primorial (p - 1)) = 1) : p ≤ a.minFac := by
  by_contra! hp
  have hq : a.minFac.Prime := Nat.minFac_prime (by omega)
  have hmem : a.minFac ∈ (primorial (p - 1)).primeFactors := by
    rw [primeFactors_primorial]
    exact Nat.mem_primesLE.mpr ⟨by omega, hq⟩
  have hd := Nat.dvd_gcd (Nat.minFac_dvd a) (Nat.dvd_of_mem_primeFactors hmem)
  rw [h] at hd
  exact hq.ne_one (Nat.dvd_one.mp hd)

/-- Lift a witness on a residue class to all large enough members of the class. -/
theorem lt_F_of_residueWitness {p n M : ℕ} (hp : p.Prime) (hn : p * p < n)
    (hM : p * primorial (p - 1) ∣ M)
    (hw : residueWitness p (n % M) = true) : n < F n := by
  have hpM : p ∣ M := (Nat.dvd_mul_right p _).trans hM
  simp only [residueWitness, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hw
  have hpn : ¬ p ∣ n := by
    intro hd
    apply hw.1
    rw [Nat.mod_mod_of_dvd _ hpM, Nat.mod_eq_zero_of_dvd hd]
  have hq : p ≤ n / p := (Nat.le_div_iff_mul_le hp.pos).mpr hn.le
  apply lt_F_of_witness hp hpn hn
  apply le_minFac_of_gcd_primorial_eq_one (hp.two_le.trans hq)
  rw [Nat.gcd_comm, Nat.gcd_rec, ← quotient_mod_primorial n M p hM, ← Nat.gcd_rec,
    Nat.gcd_comm]
  exact hw.2

/-- The six primes at most thirteen. -/
def wheel13Primes : List ℕ := [2, 3, 5, 7, 11, 13]

/-- True if no prime in the wheel certifies the residue. -/
def survivesWheel13 (r : ℕ) : Bool :=
  wheel13Primes.all (fun p => !residueWitness p r)

private theorem wheel13_prime {p : ℕ} (hp : p ∈ wheel13Primes) : p.Prime := by
  simp only [wheel13Primes, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem wheel13_dvd {p : ℕ} (hp : p ∈ wheel13Primes) :
    p * primorial (p - 1) ∣ 30030 := by
  simp only [wheel13Primes, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem wheel13_le {p : ℕ} (hp : p ∈ wheel13Primes) : p ≤ 13 := by
  simp only [wheel13Primes, List.mem_cons, List.not_mem_nil, or_false] at hp
  omega

/-- Every exception above `13²` belongs to a class surviving the wheel. -/
theorem exception_survivesWheel13 {n : ℕ} (hn : 169 < n) (hF : F n ≤ n) :
    survivesWheel13 (n % 30030) = true := by
  simp only [survivesWheel13, List.all_eq_true]
  intro p hp
  by_contra! h
  have hw : residueWitness p (n % 30030) = true := by
    cases h' : residueWitness p (n % 30030) <;> simp_all
  have hp2 : p * p < n := by nlinarith [wheel13_le hp]
  exact (not_lt_of_ge hF) (lt_F_of_residueWitness (wheel13_prime hp) hp2 (wheel13_dvd hp) hw)

/-- The same exclusion for Erdős 430, without changing its eventual quantifier. -/
theorem all_terms_prime_survivesWheel13 {n : ℕ} (hn : 169 < n)
    (h : ∀ m ∈ terms n, m.Prime) : survivesWheel13 (n % 30030) = true :=
  exception_survivesWheel13 hn ((forall_terms_prime_iff n).mp h)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- Exactly 3004 of the 30030 residue classes survive the wheel. -/
theorem wheel13_exact_count :
    ((List.range 30030).filter survivesWheel13).length = 3004 := by
  decide +kernel

/-- A rejected residue provides a proof of the desired strict inequality. -/
theorem lt_F_of_rejectedWheel13 {n : ℕ} (hn : 169 < n)
    (h : survivesWheel13 (n % 30030) = false) : n < F n := by
  apply lt_of_not_ge
  intro hF
  rw [exception_survivesWheel13 hn hF] at h
  cases h

/-- The wheel alone cannot settle the eventual question: every multiple of
its modulus survives the filter. -/
theorem survivesWheel13_of_dvd {n : ℕ} (hn : 30030 ∣ n) :
    survivesWheel13 (n % 30030) = true := by
  rw [Nat.mod_eq_zero_of_dvd hn]
  decide

end Erdos430

#print axioms Erdos430.lt_F_of_residueWitness
#print axioms Erdos430.exception_survivesWheel13
#print axioms Erdos430.all_terms_prime_survivesWheel13
#print axioms Erdos430.wheel13_exact_count

#print axioms Erdos430.lt_F_of_rejectedWheel13
#print axioms Erdos430.survivesWheel13_of_dvd
