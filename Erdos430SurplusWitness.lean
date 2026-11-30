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

/-- Some pair of successive terms of an unbounded natural sequence straddles
any target above its chosen starting term. No monotonicity is needed. -/
private theorem exists_crossing {m : ℕ → ℕ} (hm : Filter.Tendsto m Filter.atTop Filter.atTop)
    {I n : ℕ} (hI : m I < n) : ∃ i ≥ I, m i < n ∧ n ≤ m (i + 1) := by
  obtain ⟨J, hJ⟩ := Filter.eventually_atTop.mp ((Filter.tendsto_atTop.1 hm) n)
  have hex : ∃ j, n ≤ m (I + j) := ⟨J, hJ _ (by omega)⟩
  have hright := Nat.find_spec hex
  cases hj : Nat.find hex with
  | zero => simp only [hj, add_zero] at hright; omega
  | succ j =>
    refine ⟨I + j, by omega, ?_, ?_⟩
    · exact lt_of_not_ge (Nat.find_min hex (by omega : j < Nat.find hex))
    · simpa only [hj, Nat.add_succ] using hright

/-- A weighted gap bound for an unbounded sequence of semiprimes gives
pointwise surplus at any nondecreasing scale. Test the gap at the *next*
product, since that endpoint is included in the range certified by the
previous product.

For the gap approach to Erdős #385, see [Tao's 2024 note](https://terrytao.wordpress.com/2024/08/19/erdos-problem-385-the-parity-problem-and-siegel-zeroes/). -/
theorem eventually_surplus_of_semiprime_gaps (s : ℕ → ℝ) (hs : Monotone s)
    (p q : ℕ → ℕ) (hp : ∀ i, (p i).Prime) (hq : ∀ i, (q i).Prime)
    (hpq : ∀ i, p i ≤ q i)
    (hdiv : Filter.Tendsto (fun i => p i * q i) Filter.atTop Filter.atTop)
    (hgap : ∀ᶠ i in Filter.atTop,
      ((p (i + 1) * q (i + 1) : ℕ) : ℝ) +
        s (p (i + 1) * q (i + 1)) ≤
        ((p i * q i : ℕ) : ℝ) + p i) :
    ∀ᶠ n : ℕ in Filter.atTop, (n : ℝ) + s n ≤ F n := by
  obtain ⟨I, hI⟩ := Filter.eventually_atTop.mp hgap
  refine Filter.eventually_atTop.mpr ⟨p I * q I + 1, fun n hn => ?_⟩
  obtain ⟨i, hi, hleft, hright⟩ := exists_crossing hdiv (show p I * q I < n by omega)
  have hpmin : p i ≤ (q i).minFac := by rw [(hq i).minFac_eq]; exact hpq i
  have hmin := minFac_mul_eq_left_of_le_minFac (hp i) (hpq i) hpmin
  have hp2 := (hp i).two_le
  have hq2 := (hq i).two_le
  have hw : p i * q i + p i ∈ values n :=
    ⟨p i * q i, hleft, by nlinarith, Nat.not_prime_mul (by omega) (by omega), by rw [hmin]⟩
  have hr : (n : ℝ) ≤ ((p (i + 1) * q (i + 1) : ℕ) : ℝ) := by exact_mod_cast hright
  calc
    (n : ℝ) + s n ≤ _ :=
      add_le_add hr (hs hright)
    _ ≤ _ := hI i hi
    _ ≤ (F n : ℝ) := by exact_mod_cast le_F hw

/-- The square-root specialization of the weighted semiprime-gap bound. -/
theorem eventually_sqrt_surplus_of_semiprime_gaps {c : ℝ} (hc : 0 ≤ c)
    (p q : ℕ → ℕ) (hp : ∀ i, (p i).Prime) (hq : ∀ i, (q i).Prime)
    (hpq : ∀ i, p i ≤ q i)
    (hdiv : Filter.Tendsto (fun i => p i * q i) Filter.atTop Filter.atTop)
    (hgap : ∀ᶠ i in Filter.atTop,
      ((p (i + 1) * q (i + 1) : ℕ) : ℝ) +
        c * √((p (i + 1) * q (i + 1) : ℕ) : ℝ) ≤
        ((p i * q i : ℕ) : ℝ) + p i) :
    ∀ᶠ n : ℕ in Filter.atTop, (n : ℝ) + c * √(n : ℝ) ≤ F n :=
  eventually_surplus_of_semiprime_gaps (fun n => c * √(n : ℝ))
    (fun _ _ hij => mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by exact_mod_cast hij)) hc)
    p q hp hq hpq hdiv hgap

/-- A pointwise surplus bounded below by any diverging function would settle
both eventual problems: #430 (equivalently #385(i)) and #385(ii). -/
theorem eventual_problems_of_surplus {s : ℕ → ℝ}
    (hs : Filter.Tendsto s Filter.atTop Filter.atTop)
    (hF : ∀ᶠ n : ℕ in Filter.atTop, (n : ℝ) + s n ≤ F n) :
    (∀ᶠ n in Filter.atTop, ¬ ∀ m ∈ terms n, m.Prime) ∧
      Filter.Tendsto (fun n => F n - n) Filter.atTop Filter.atTop := by
  have ht (K : ℕ) : ∀ᶠ n in Filter.atTop, n + K ≤ F n := by
    filter_upwards [hF, (Filter.tendsto_atTop.1 hs) (K : ℝ)] with n hn hk
    have hreal : (n : ℝ) + K ≤ F n := by linarith
    exact_mod_cast hreal
  exact ⟨erdos430_iff_erdos385_i.mpr
      ((ht 1).mono fun _ hn => by omega),
    Filter.tendsto_atTop.2 fun K => (ht K).mono fun _ hn => by omega⟩

/-- In particular, a positive pointwise square-root surplus would settle both
eventual questions. -/
theorem eventual_problems_of_sqrt_surplus {c : ℝ} (hc : 0 < c)
    (hs : ∀ᶠ n : ℕ in Filter.atTop, (n : ℝ) + c * √(n : ℝ) ≤ F n) :
    (∀ᶠ n in Filter.atTop, ¬ ∀ m ∈ terms n, m.Prime) ∧
      Filter.Tendsto (fun n => F n - n) Filter.atTop Filter.atTop := by
  have hsqrt : Filter.Tendsto (fun n : ℕ => √(n : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  apply eventual_problems_of_surplus _ hs
  apply Filter.tendsto_atTop.2
  intro K
  filter_upwards [(Filter.tendsto_atTop.1 hsqrt) (K / c)] with n hn
  have ht := (div_le_iff₀ hc).mp hn
  simpa only [mul_comm] using ht

/-- An explicit balanced-semiprime criterion: consecutive products may be
at most `b√(next)` apart, while the smaller prime at the previous product
is at least `a√(next)`. A fixed margin `a-b>0` would settle both problems. -/
theorem eventual_problems_of_balanced_semiprime_gaps {a b : ℝ} (hab : b < a)
    (p q : ℕ → ℕ) (hp : ∀ i, (p i).Prime) (hq : ∀ i, (q i).Prime)
    (hpq : ∀ i, p i ≤ q i)
    (hdiv : Filter.Tendsto (fun i => p i * q i) Filter.atTop Filter.atTop)
    (hgap : ∀ᶠ i in Filter.atTop,
      ((p (i + 1) * q (i + 1) : ℕ) : ℝ) - ((p i * q i : ℕ) : ℝ) ≤
        b * √((p (i + 1) * q (i + 1) : ℕ) : ℝ))
    (hbalance : ∀ᶠ i in Filter.atTop,
      a * √((p (i + 1) * q (i + 1) : ℕ) : ℝ) ≤ p i) :
    (∀ᶠ n in Filter.atTop, ¬ ∀ m ∈ terms n, m.Prime) ∧
      Filter.Tendsto (fun n => F n - n) Filter.atTop Filter.atTop := by
  have hc : 0 < a - b := sub_pos.mpr hab
  apply eventual_problems_of_sqrt_surplus hc
  apply eventually_sqrt_surplus_of_semiprime_gaps hc.le p q hp hq hpq hdiv
  filter_upwards [hgap, hbalance] with i hg hb
  rw [sub_mul]
  linarith


end Erdos430

#print axioms Erdos430.add_lt_F_iff_remainder
#print axioms Erdos430.exists_prime_in_window_of_add_lt_F
#print axioms Erdos430.F_le_add_of_no_prime_in_window

#print axioms Erdos430.add_lt_F_iff_prime_quotient

#print axioms Erdos430.add_lt_F_iff_semiprime_interval

#print axioms Erdos430.add_lt_F_of_semiprime_interval
#print axioms Erdos430.add_lt_F_of_semiprime_chain

#print axioms Erdos430.eventually_sqrt_surplus_of_semiprime_gaps
#print axioms Erdos430.eventual_problems_of_sqrt_surplus

#print axioms Erdos430.eventual_problems_of_balanced_semiprime_gaps

#print axioms Erdos430.eventually_surplus_of_semiprime_gaps
#print axioms Erdos430.eventual_problems_of_surplus
