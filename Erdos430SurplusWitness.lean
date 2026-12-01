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


theorem F_mono : Monotone F := by
  intro a b hab
  apply F_le_iff.mpr
  rintro _ ⟨m, hm, hm1, hmp, rfl⟩
  exact le_F ⟨m, hm.trans_le hab, hm1, hmp, rfl⟩


/-- A positive surplus test at a left endpoint covers nearby integers
with a smaller coefficient. The spare margin pays for the growth of
both the integer and the square-root term. -/
theorem sqrt_surplus_of_left_sample {c₁ c₂ : ℝ} {m n : ℕ}
    (hc : c₁ < c₂) (hc₂ : c₂ ≤ 1) (hm : 1 ≤ m) (hmn : m ≤ n)
    (hgap : (n : ℝ) - m ≤ (c₂ - c₁) * √(n : ℝ) / 4)
    (hF : (m : ℝ) + c₂ * √(m : ℝ) ≤ F m) :
    (n : ℝ) + c₁ * √(n : ℝ) ≤ F n := by
  have hle : (m : ℝ) ≤ n := by exact_mod_cast hmn
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hs := Real.sqrt_le_sqrt hle
  have hs1 : 1 ≤ √(m : ℝ) := by simpa using Real.sqrt_le_sqrt hm'
  have hu := Real.sq_sqrt (show 0 ≤ (m : ℝ) by positivity)
  have hv := Real.sq_sqrt (show 0 ≤ (n : ℝ) by positivity)
  have hdiff : √(n : ℝ) - √(m : ℝ) ≤ (n : ℝ) - m := by
    have hmul := mul_le_mul_of_nonneg_left
      (show 1 ≤ √(n : ℝ) + √(m : ℝ) by linarith) (sub_nonneg.mpr hs)
    nlinarith
  have hcost : c₂ * (√(n : ℝ) - √(m : ℝ)) ≤ (n : ℝ) - m := by
    linarith [mul_le_mul_of_nonneg_right hc₂ (sub_nonneg.mpr hs)]
  have hmargin : 0 ≤ (c₂ - c₁) * √(n : ℝ) := by positivity
  have hmono : (F m : ℝ) ≤ F n := by exact_mod_cast F_mono hmn
  nlinarith

/-- To certify an entire natural-number interval, test just its left-hand
grid points, retaining the specified square-root margin. -/
theorem sqrt_surplus_on_Icc_of_grid {c₁ c₂ : ℝ} {a b d : ℕ}
    (hc : c₁ < c₂) (hc₂ : c₂ ≤ 1) (ha : 1 ≤ a) (hd : 0 < d)
    (hstep : (d : ℝ) ≤ (c₂ - c₁) * √(a : ℝ) / 4)
    (hgrid : ∀ j : ℕ, a + d * j ≤ b →
      ((a + d * j : ℕ) : ℝ) + c₂ * √((a + d * j : ℕ) : ℝ) ≤ F (a + d * j)) :
    ∀ n ∈ Finset.Icc a b, (n : ℝ) + c₁ * √(n : ℝ) ≤ F n := by
  intro n hn
  obtain ⟨han, hnb⟩ := Finset.mem_Icc.mp hn
  let j := (n - a) / d
  have hdiv : (n - a) % d + d * j = n - a := Nat.mod_add_div (n - a) d
  have hle : a + d * j ≤ n := by omega
  have hgap : (n : ℝ) - ((a + d * j : ℕ) : ℝ) ≤ d := by
    have hmod := Nat.mod_lt (n - a) hd
    have hnat : n ≤ a + d * j + d := by omega
    exact sub_le_iff_le_add.mpr (by exact_mod_cast (by simpa only [add_comm d] using hnat : n ≤ d + (a + d * j)))
  have hs := Real.sqrt_le_sqrt (show (a : ℝ) ≤ n by exact_mod_cast han)
  refine sqrt_surplus_of_left_sample hc hc₂ (by omega) hle
    (hgap.trans (hstep.trans ?_)) (hgrid j (hle.trans hnb))
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr hc.le))
    (by norm_num)

/-- A single failure at the lower coefficient forces a cluster of
failures at the higher coefficient immediately to its left. -/
theorem fails_sqrt_surplus_on_left {c₁ c₂ : ℝ} {n m : ℕ}
    (hc : c₁ < c₂) (hc₂ : c₂ ≤ 1) (hm : 1 ≤ m) (hmn : m ≤ n)
    (hgap : (n : ℝ) - m ≤ (c₂ - c₁) * √(n : ℝ) / 4)
    (hn : (F n : ℝ) < n + c₁ * √(n : ℝ)) :
    (F m : ℝ) < m + c₂ * √(m : ℝ) :=
  lt_of_not_ge fun h => (not_le_of_gt hn) (sqrt_surplus_of_left_sample hc hc₂ hm hmn hgap h)


/-- Size of the finite exceptional set at coefficient `c`, counting
all natural numbers at most `N`. -/
noncomputable def sqrtExceptionCount (c : ℝ) (N : ℕ) : ℕ :=
  ((Finset.range (N + 1)).filter
    fun n => (F n : ℝ) < n + c * √(n : ℝ)).card

/-- A failure at `c₁` produces at least (c₂−c₁)√n/4 failures at `c₂`,
so a density-zero bound alone is not the relevant threshold for this argument. -/
theorem sqrtExceptionCount_lower_of_failure {c₁ c₂ : ℝ} {n : ℕ}
    (hc₁ : 0 < c₁) (hc : c₁ < c₂) (hc₂ : c₂ ≤ 1) (hn : 1 ≤ n)
    (hF : (F n : ℝ) < n + c₁ * √(n : ℝ)) :
    (c₂ - c₁) * √(n : ℝ) / 4 ≤ sqrtExceptionCount c₂ n := by
  let r : ℝ := (c₂ - c₁) * √(n : ℝ) / 4
  let d : ℕ := ⌊r⌋₊
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hsq : √(n : ℝ) ≤ n := by
    calc
      _ ≤ √((n : ℝ) ^ 2) := Real.sqrt_le_sqrt (by nlinarith [mul_nonneg (sub_nonneg.mpr hn') (show 0 ≤ (n : ℝ) by positivity)])
      _ = _ := Real.sqrt_sq (by positivity)
  have he : (d : ℝ) ≤ r := Nat.floor_le hr
  have hlt : r < n := by
    have h := mul_le_mul_of_nonneg_right (show c₂ - c₁ ≤ 1 by linarith)
      (Real.sqrt_nonneg (n : ℝ))
    dsimp [r]
    nlinarith
  have hd : d < n := by exact_mod_cast he.trans_lt hlt
  have hsub : Finset.Icc (n - d) n ⊆
      (Finset.range (n + 1)).filter (fun m => (F m : ℝ) < m + c₂ * √(m : ℝ)) := by
    intro m hm
    obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hm
    have hgNat : n ≤ m + d := by omega
    have hg : (n : ℝ) - m ≤ d := sub_le_iff_le_add.mpr (by exact_mod_cast (by simpa only [add_comm d] using hgNat : n ≤ d + m))
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
      fails_sqrt_surplus_on_left hc hc₂ (by omega) hu (hg.trans he) hF⟩
  have hcard := Finset.card_le_card hsub
  rw [Nat.card_Icc, show n + 1 - (n - d) = d + 1 by omega] at hcard
  have hcReal : ((d + 1 : ℕ) : ℝ) ≤ sqrtExceptionCount c₂ n := by exact_mod_cast hcard
  exact (Nat.lt_floor_add_one r).le.trans (by simpa using hcReal)

/-- A quantitative exception bound below the forced cluster size gives a
pointwise square-root surplus, and therefore settles both eventual questions.
For example, an o(√N) bound would imply the displayed premise. -/
theorem eventual_problems_of_sqrt_exception_bound {c₁ c₂ : ℝ}
    (hc₁ : 0 < c₁) (hc : c₁ < c₂) (hc₂ : c₂ ≤ 1)
    (hcount : ∀ᶠ n : ℕ in Filter.atTop,
      (sqrtExceptionCount c₂ n : ℝ) < (c₂ - c₁) * √(n : ℝ) / 4) :
    (∀ᶠ n in Filter.atTop, ¬ ∀ m ∈ terms n, m.Prime) ∧
      Filter.Tendsto (fun n => F n - n) Filter.atTop Filter.atTop := by
  apply eventual_problems_of_sqrt_surplus hc₁
  filter_upwards [hcount, Filter.eventually_ge_atTop (1 : ℕ)] with n hcn hn
  by_contra! hF
  exact (not_le_of_gt hcn) (sqrtExceptionCount_lower_of_failure hc₁ hc hc₂ hn hF)

/-- An exception count of order o(√N) at any fixed coefficient in (0,1]
would settle #385(i), #385(ii), and the equivalent #430. -/
theorem eventual_problems_of_sqrt_exception_littleO {c : ℝ}
    (hc : 0 < c) (hc₁ : c ≤ 1)
    (h : Asymptotics.IsLittleO Filter.atTop
      (fun n : ℕ => (sqrtExceptionCount c n : ℝ)) (fun n : ℕ => √(n : ℝ))) :
    (∀ᶠ n in Filter.atTop, ¬ ∀ m ∈ terms n, m.Prime) ∧
      Filter.Tendsto (fun n => F n - n) Filter.atTop Filter.atTop := by
  apply eventual_problems_of_sqrt_exception_bound (c₁ := c / 2)
    (by positivity) (by linarith) hc₁
  have H := h.bound (show 0 < c / 16 by positivity)
  filter_upwards [H, Filter.eventually_ge_atTop (1 : ℕ)] with n hN hn
  have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hs := Real.sqrt_pos.2 hnR
  simp only [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hs.le] at hN
  have hpos := mul_pos hc hs
  linarith

private theorem record_eq {j : ℕ} (h : F j < F (j + 1)) :
    1 < j ∧ ¬ j.Prime ∧ F (j + 1) = j + j.minFac := by
  have hex : ∃ x ∈ values (j + 1), F j < x := by
    by_contra! hn
    exact (not_le_of_gt h) (F_le_iff.mpr hn)
  obtain ⟨x, ⟨m, hm, hm1, hmp, rfl⟩, hmx⟩ := hex
  have he : m = j := by
    by_contra hne
    have hl : m < j := by omega
    exact (not_le_of_gt hmx) (le_F ⟨m, hl, hm1, hmp, rfl⟩)
  subst m
  refine ⟨hm1, hmp, le_antisymm ?_ (le_F ⟨j, by omega, hm1, hmp, rfl⟩)⟩
  apply F_le_iff.mpr
  rintro _ ⟨m, hm, hm1, hmp, rfl⟩
  by_cases he : m = j
  · simp [he]
  · exact (le_F (n := j) ⟨m, by omega, hm1, hmp, rfl⟩).trans hmx.le

private theorem exists_next_record (hF : Filter.Tendsto F Filter.atTop Filter.atTop)
    (k : ℕ) : ∃ j, k ≤ j ∧ F k < F (j + 1) := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp ((Filter.tendsto_atTop.1 hF) (F k + 1))
  exact ⟨max N k, le_max_right _ _, by have := hN (max N k + 1) (by omega); omega⟩

private noncomputable def nextRecord
    (hF : Filter.Tendsto F Filter.atTop Filter.atTop) (k : ℕ) : ℕ :=
  Nat.find (exists_next_record hF k)

private theorem nextRecord_ge (hF : Filter.Tendsto F Filter.atTop Filter.atTop) (k : ℕ) :
    k ≤ nextRecord hF k := (Nat.find_spec (exists_next_record hF k)).1

private theorem nextRecord_value (hF : Filter.Tendsto F Filter.atTop Filter.atTop) (k : ℕ) :
    F (nextRecord hF k) = F k := by
  have hg := nextRecord_ge hF k
  refine le_antisymm ?_ (F_mono hg)
  by_cases h : nextRecord hF k = k
  · simp [h]
  · by_contra! hgt
    have hmin := Nat.find_min' (exists_next_record hF k)
      (m := nextRecord hF k - 1)
      (show k ≤ nextRecord hF k - 1 ∧ F k < F ((nextRecord hF k - 1) + 1) by
        have he : (nextRecord hF k - 1) + 1 = nextRecord hF k := by omega
        rw [he]
        exact ⟨by omega, hgt⟩)
    change nextRecord hF k ≤ nextRecord hF k - 1 at hmin
    omega

private theorem nextRecord_isRecord (hF : Filter.Tendsto F Filter.atTop Filter.atTop) (k : ℕ) :
    F (nextRecord hF k) < F (nextRecord hF k + 1) := by
  rw [nextRecord_value]
  exact (Nat.find_spec (exists_next_record hF k)).2

private theorem semiprime_of_minFac_large {m : ℕ} (hm : 1 < m) (hmn : ¬ m.Prime)
    (hlarge : m < m.minFac ^ 3) :
    ∃ p q, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p * q = m ∧ p = m.minFac := by
  set p := m.minFac with hpdef
  have hp : p.Prime := Nat.minFac_prime (by omega)
  obtain ⟨q, hq⟩ := Nat.minFac_dvd m
  change m = p * q at hq
  have hsq : p ^ 2 ≤ m := Nat.minFac_sq_le_self (by omega) hmn
  have hp2 := hp.two_le
  have hpq : p ≤ q := by nlinarith
  have hqp : q.Prime := by
    by_contra hnp
    have hqm : q.minFac ∣ m := hq ▸ Dvd.dvd.mul_left (Nat.minFac_dvd q) p
    have hqp' := Nat.minFac_prime (show q ≠ 1 by omega)
    have hmin : p ≤ q.minFac := Nat.minFac_le_of_dvd hqp'.two_le hqm
    have hq2 := Nat.minFac_sq_le_self (show 0 < q by omega) hnp
    have hpq2 : p * p ≤ q := (Nat.mul_le_mul hmin hmin).trans (by simpa [pow_two] using hq2)
    have := Nat.mul_le_mul_left p hpq2
    change m < p ^ 3 at hlarge
    nlinarith
  exact ⟨p, q, hp, hqp, hpq, hq.symm, rfl⟩

/-- At any nondecreasing scale whose cube eventually dominates its argument
(in the form shown below), the weighted semiprime gap condition is necessary
as well as sufficient. In the converse, use the composites at which F jumps. -/
theorem eventually_surplus_iff_semiprime_gaps (s : ℕ → ℝ) (hs : Monotone s)
    (hcub : ∀ᶠ n : ℕ in Filter.atTop, (n : ℝ) ≤ (1 + s n) ^ 3) :
    (∀ᶠ n : ℕ in Filter.atTop, (n : ℝ) + s n ≤ F n) ↔
      ∃ p q : ℕ → ℕ, StrictMono (fun i => p i * q i) ∧
        (∀ i, (p i).Prime ∧ (q i).Prime ∧ p i ≤ q i) ∧
        (∀ i : ℕ,
          ((p (i + 1) * q (i + 1) : ℕ) : ℝ) + s (p (i + 1) * q (i + 1)) ≤
            ((p i * q i : ℕ) : ℝ) + p i) := by
  constructor
  · intro h
    have hF : Filter.Tendsto F Filter.atTop Filter.atTop := by
      apply Filter.tendsto_atTop.2
      intro N
      exact Filter.eventually_atTop.mpr ⟨max 7 N, fun n hn => by
        by_cases he : n % 2 = 0
        · exact (by omega : N ≤ n).trans (le_F_of_even (by omega) he)
        · exact (by omega : N ≤ n).trans (lt_F_of_odd (by omega) (by omega)).le⟩
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (h.and hcub)
    let m : ℕ → ℕ := Nat.rec (nextRecord hF N) (fun _ j => nextRecord hF (j + 1))
    have hstep (i : ℕ) : m i + 1 ≤ m (i + 1) := nextRecord_ge hF (m i + 1)
    have hmono : StrictMono m := strictMono_nat_of_lt_succ fun i => by have := hstep i; omega
    have hg (i : ℕ) : N ≤ m i := (nextRecord_ge hF N).trans (hmono.monotone (Nat.zero_le i))
    have hr (i : ℕ) : F (m i) < F (m i + 1) := by
      cases i with
      | zero => exact nextRecord_isRecord hF N
      | succ i => exact nextRecord_isRecord hF (m i + 1)
    have hrec (i : ℕ) := record_eq (hr i)
    have hf (i : ℕ) : F (m (i + 1)) = m i + (m i).minFac :=
      (nextRecord_value hF (m i + 1)).trans (hrec i).2.2
    have hpair (i : ℕ) : ∃ p q, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p * q = m i ∧
        p = (m i).minFac := by
      obtain ⟨hsur, hcube⟩ := hN (m i + 1) (by have := hg i; omega)
      rw [(hrec i).2.2] at hsur
      push_cast at hsur hcube
      have hp : 1 + s (m i + 1) ≤ ((m i).minFac : ℝ) := by linarith
      have hc : (Nat.cast (m i) : ℝ) + 1 ≤ ((m i).minFac : ℝ) ^ 3 := by
        by_cases hz : 0 ≤ 1 + s (m i + 1)
        · exact hcube.trans (pow_le_pow_left₀ hz hp 3)
        · have hn : (1 + s (m i + 1)) ^ 3 ≤ 0 := by
            rw [pow_succ]; exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (by linarith)
          linarith [Nat.cast_nonneg (α := ℝ) (m i)]
      apply semiprime_of_minFac_large (hrec i).1 (hrec i).2.1
      have hcast : ((m i + 1 : ℕ) : ℝ) ≤ (((m i).minFac ^ 3 : ℕ) : ℝ) := by
        push_cast
        exact hc
      exact Nat.lt_of_succ_le (by exact_mod_cast hcast)
    choose p q hgood using hpair
    have hm (i : ℕ) : p i * q i = m i := (hgood i).2.2.2.1
    refine ⟨p, q, ?_, fun i => ⟨(hgood i).1, (hgood i).2.1, (hgood i).2.2.1⟩, ?_⟩
    · intro i j hij
      simpa only [hm] using hmono hij
    · intro i
      have hnext := (hN (m (i + 1)) (hg (i + 1))).1
      rw [hf] at hnext
      rw [hm (i + 1), hm i, (hgood i).2.2.2.2]
      simpa only [Nat.cast_add] using hnext
  · rintro ⟨p, q, hmono, hpr, hgap⟩
    exact eventually_surplus_of_semiprime_gaps s hs p q
      (fun i => (hpr i).1) (fun i => (hpr i).2.1) (fun i => (hpr i).2.2)
      hmono.tendsto_atTop (Filter.Eventually.of_forall hgap)

open Filter in
/-- At any fixed positive square-root proportion, eventual pointwise surplus
is equivalent to a weighted chain of strictly increasing semiprime products. -/
theorem eventually_sqrt_surplus_iff_semiprime_gaps {c : ℝ} (hc : 0 < c) :
    (∀ᶠ n : ℕ in atTop, (n : ℝ) + c * √(n : ℝ) ≤ F n) ↔
      ∃ p q : ℕ → ℕ, StrictMono (fun i => p i * q i) ∧
        (∀ i, (p i).Prime ∧ (q i).Prime ∧ p i ≤ q i) ∧
        (∀ i : ℕ,
          ((p (i + 1) * q (i + 1) : ℕ) : ℝ) +
            c * √((p (i + 1) * q (i + 1) : ℕ) : ℝ) ≤
            ((p i * q i : ℕ) : ℝ) + p i) := by
  apply eventually_surplus_iff_semiprime_gaps (fun n => c * √(n : ℝ))
  · intro a b hab
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by exact_mod_cast hab)) hc.le
  · have ht : Tendsto (fun n : ℕ => √(n : ℝ)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
    filter_upwards [(tendsto_atTop.1 ht) (1 / c ^ 3)] with n hn
    have h := (div_le_iff₀ (pow_pos hc 3)).mp hn
    have hs0 : 0 ≤ √(n : ℝ) := Real.sqrt_nonneg _
    have hs2 : (√(n : ℝ)) ^ 2 = n := Real.sq_sqrt (by positivity)
    have hmul := mul_le_mul_of_nonneg_left h (sq_nonneg (√(n : ℝ)))
    calc
      (n : ℝ) = (√(n : ℝ)) ^ 2 := hs2.symm
      _ ≤ (√(n : ℝ)) ^ 2 * (√(n : ℝ) * c ^ 3) := by simpa using hmul
      _ = (c * √(n : ℝ)) ^ 3 := by ring
      _ ≤ (1 + c * √(n : ℝ)) ^ 3 :=
        pow_le_pow_left₀ (mul_nonneg hc.le hs0) (by linarith) _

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

#print axioms Erdos430.eventually_surplus_iff_semiprime_gaps
#print axioms Erdos430.eventually_sqrt_surplus_iff_semiprime_gaps

#print axioms Erdos430.sqrt_surplus_of_left_sample
#print axioms Erdos430.sqrt_surplus_on_Icc_of_grid
#print axioms Erdos430.fails_sqrt_surplus_on_left

#print axioms Erdos430.sqrtExceptionCount_lower_of_failure
#print axioms Erdos430.eventual_problems_of_sqrt_exception_bound
#print axioms Erdos430.eventual_problems_of_sqrt_exception_littleO
