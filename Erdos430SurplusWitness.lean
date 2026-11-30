module

public import Erdos430

@[expose] public section

namespace Erdos430

private theorem minFac_mul_eq_left_of_le_minFac {p k : ℕ}
    (hp : p.Prime) (_hk : p ≤ k) (hmin : p ≤ k.minFac) :
    (p * k).minFac = p := by
  have hp2 := hp.two_le
  have hq := Nat.minFac_prime (show p * k ≠ 1 by
    intro h
    exact absurd (Nat.eq_one_of_mul_eq_one_right h) (by omega))
  refine le_antisymm (Nat.minFac_le_of_dvd hp2 (dvd_mul_right p k)) ?_
  rcases (Nat.Prime.dvd_mul hq).mp (Nat.minFac_dvd (p * k)) with h | h
  · exact ((Nat.prime_dvd_prime_iff_eq hq hp).mp h).ge
  · exact hmin.trans (Nat.minFac_le_of_dvd hq.two_le h)

/-- Exact witness criterion at any nonnegative surplus threshold. The same prime
must satisfy both the quotient roughness test and the genuine slack condition
`n % p + T < p`. The positive remainder excludes `p ∣ n`. -/
theorem add_lt_F_iff_remainder (n T : ℕ) :
    n + T < F n ↔
      ∃ p, p.Prime ∧ 0 < n % p ∧ n % p + T < p ∧ p * p < n ∧
        p ≤ (n / p).minFac := by
  constructor
  · intro h
    have hex : ∃ x ∈ values n, n + T < x := by
      by_contra! hne
      exact (not_le_of_gt h) (F_le_iff.mpr hne)
    obtain ⟨x, ⟨m, hmn, hm1, hmp, rfl⟩, hx⟩ := hex
    set p := m.minFac with hpdef
    have hp := Nat.minFac_prime (by omega : m ≠ 1)
    change p.Prime at hp
    have hp2 := hp.two_le
    obtain ⟨k, hk⟩ := Nat.minFac_dvd m
    change m = p * k at hk
    have hsq : p ^ 2 ≤ m := Nat.minFac_sq_le_self (by omega) hmp
    have hpk : p ≤ k := by nlinarith
    have hdiv : n / p = k := by
      apply Nat.div_eq_of_lt_le
      · nlinarith
      · nlinarith
    have hr : n % p + p * k = n := by rw [← hdiv]; exact Nat.mod_add_div n p
    refine ⟨p, hp, by omega, by omega, by nlinarith, ?_⟩
    rw [hdiv]
    have hk1 : k ≠ 1 := by omega
    exact Nat.minFac_le_of_dvd (Nat.minFac_prime hk1).two_le
      (hk ▸ Dvd.dvd.mul_left (Nat.minFac_dvd k) p)
  · rintro ⟨p, hp, hr0, hslack, hsquare, hmin⟩
    have hk : p ≤ n / p := (Nat.le_div_iff_mul_le hp.pos).mpr hsquare.le
    have hp2 := hp.two_le
    have hminfac := minFac_mul_eq_left_of_le_minFac hp hk hmin
    have hr := Nat.mod_add_div n p
    have hlt : p * (n / p) < n := by omega
    have hm : 1 < p * (n / p) := by nlinarith
    have hnc : ¬ (p * (n / p)).Prime := Nat.not_prime_mul (by omega) (by omega)
    have hv : p * (n / p) + p ∈ values n := ⟨p * (n / p), hlt, hm, hnc, by rw [hminfac]⟩
    exact lt_of_lt_of_le (by omega) (le_F hv)

/-- Above the cube-root scale the rough quotient in the exact witness criterion
must itself be prime. Thus near-square-root surplus is exactly a prime-pair problem,
rather than merely implied by the existence of a suitable prime pair. -/
theorem add_lt_F_iff_prime_quotient (n T : ℕ) (hlarge : n ≤ (T + 2) ^ 3) :
    n + T < F n ↔
      ∃ p, p.Prime ∧ 0 < n % p ∧ n % p + T < p ∧ p * p < n ∧
        (n / p).Prime := by
  rw [add_lt_F_iff_remainder]
  constructor
  · rintro ⟨p, hp, hr, hslack, hsq, hmin⟩
    have hpbig : T + 2 ≤ p := by omega
    have hc : n ≤ p ^ 3 := hlarge.trans (Nat.pow_le_pow_left hpbig _)
    have hv := Nat.mod_add_div n p
    have hmul : p * (n / p) < p * (p * p) := by nlinarith
    have hquotlt : n / p < p * p := Nat.lt_of_mul_lt_mul_left hmul
    have hquotge : p ≤ n / p := (Nat.le_div_iff_mul_le hp.pos).mpr hsq.le
    refine ⟨p, hp, hr, hslack, hsq, ?_⟩
    by_contra hnp
    have ht := Nat.minFac_sq_le_self (show 0 < n / p by omega) hnp
    have hpp := Nat.mul_le_mul hmin hmin
    rw [pow_two] at ht
    omega
  · rintro ⟨p, hp, hr, hslack, hsq, hq⟩
    refine ⟨p, hp, hr, hslack, hsq, ?_⟩
    rw [hq.minFac_eq]
    exact (Nat.le_div_iff_mul_le hp.pos).mpr hsq.le

/-- A semiprime interval certifies a surplus at any threshold. No cube-root
assumption is needed for this direction. -/
theorem add_lt_F_of_semiprime_interval {n T p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hle : p ≤ q) (hlt : p * q < n)
    (hclose : n + T < p * q + p) : n + T < F n := by
  have hp2 := hp.two_le
  have hq2 := hq.two_le
  have hminq : p ≤ q.minFac := by rwa [hq.minFac_eq]
  have hmin := minFac_mul_eq_left_of_le_minFac hp hle hminq
  have hmem : p * q + p ∈ values n :=
    ⟨p * q, hlt, by nlinarith, Nat.not_prime_mul (by omega) (by omega), by rw [hmin]⟩
  exact lt_of_lt_of_le hclose (le_F hmem)

/-- A chain of overlapping semiprime intervals proves the surplus bound for
every integer between its first left endpoint and its last right endpoint.
The strict bridge inequality is exactly what prevents an uncovered integer
at an endpoint; increasing products are not required. -/
theorem add_lt_F_of_semiprime_chain (T k : ℕ) (p q : ℕ → ℕ)
    (hp : ∀ i ≤ k, (p i).Prime) (hq : ∀ i ≤ k, (q i).Prime)
    (hle : ∀ i ≤ k, p i ≤ q i)
    (hbridge : ∀ i < k, p (i + 1) * q (i + 1) + T < p i * q i + p i) :
    ∀ n, p 0 * q 0 < n → n + T < p k * q k + p k → n + T < F n := by
  induction k with
  | zero =>
    intro n hleft hright
    exact add_lt_F_of_semiprime_interval (hp 0 le_rfl) (hq 0 le_rfl)
      (hle 0 le_rfl) hleft hright
  | succ k ih =>
    intro n hleft hright
    by_cases hprev : n + T < p k * q k + p k
    · exact ih (fun i hi => hp i (by omega)) (fun i hi => hq i (by omega))
        (fun i hi => hle i (by omega)) (fun i hi => hbridge i (by omega)) n hleft hprev
    · have hb := hbridge k (by omega)
      exact add_lt_F_of_semiprime_interval (hp _ le_rfl) (hq _ le_rfl) (hle _ le_rfl)
        (by omega) hright

/-- At high surplus the question becomes exact coverage by intervals attached
to semiprimes: the interval from `p*q` to `p*q+p-T` must contain `n` strictly. -/
theorem add_lt_F_iff_semiprime_interval (n T : ℕ) (hlarge : n ≤ (T + 2) ^ 3) :
    n + T < F n ↔
      ∃ p q, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p * q < n ∧ n + T < p * q + p := by
  constructor
  · intro h
    obtain ⟨p, hp, hr, hslack, hs, hq⟩ := (add_lt_F_iff_prime_quotient n T hlarge).mp h
    have hv := Nat.mod_add_div n p
    exact ⟨p, n / p, hp, hq, (Nat.le_div_iff_mul_le hp.pos).mpr hs.le, by omega, by omega⟩
  · rintro ⟨p, q, hp, hq, hle, hlt, hclose⟩
    exact add_lt_F_of_semiprime_interval hp hq hle hlt hclose

/-- Beyond the single square-root ceiling, all witnesses must be in this prime
window. This follows without estimating the distribution of primes. -/
theorem exists_prime_in_window_of_add_lt_F {n T : ℕ} (h : n + T < F n) :
    ∃ p, p.Prime ∧ T + 1 < p ∧ p * p < n := by
  obtain ⟨p, hp, hr, hslack, hsq, _⟩ := (add_lt_F_iff_remainder n T).mp h
  exact ⟨p, hp, by omega, hsq⟩

/-- A prime window with no primes certifies a pointwise upper bound on the
surplus, regardless of the quotient roughness test. -/
theorem F_le_add_of_no_prime_in_window {n T : ℕ}
    (h : ∀ p, p.Prime → T + 1 < p → n ≤ p * p) : F n ≤ n + T := by
  apply le_of_not_gt
  intro hf
  obtain ⟨p, hp, hT, hsq⟩ := exists_prime_in_window_of_add_lt_F hf
  exact (not_lt_of_ge (h p hp hT)) hsq

end Erdos430

#print axioms Erdos430.add_lt_F_iff_remainder
#print axioms Erdos430.exists_prime_in_window_of_add_lt_F
#print axioms Erdos430.F_le_add_of_no_prime_in_window

#print axioms Erdos430.add_lt_F_iff_prime_quotient

#print axioms Erdos430.add_lt_F_iff_semiprime_interval

#print axioms Erdos430.add_lt_F_of_semiprime_interval
#print axioms Erdos430.add_lt_F_of_semiprime_chain
