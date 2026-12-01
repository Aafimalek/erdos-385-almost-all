module

public import Mathlib.NumberTheory.AbelSummation
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Tactic

/-!
# Partial summation of the short prime polynomial

We isolate the smooth main term from the Chebyshev error on a real
half-open interval. The weight is normalized so that the prime sum
has coefficient `p^(-1-it)`.
-/

@[expose] public section

open Complex Finset MeasureTheory Set
open scoped Interval

noncomputable section

namespace Erdos430Sqrt.PrimeAbel

def phase (t x : ℝ) : ℂ := Complex.exp ((-((t : ℂ) * I)) * (Real.log x : ℂ))

def scale (x : ℝ) : ℂ := ((Real.log x)⁻¹ : ℝ)

def weight (t x : ℝ) : ℂ := scale x * (phase t x / (x : ℂ))

def dscale (x : ℝ) : ℂ := (-(x * Real.log x ^ 2)⁻¹ : ℝ)

def dweight (t x : ℝ) : ℂ :=
  dscale x * (phase t x / (x : ℂ)) +
    scale x * (((-((t : ℂ) * I)) - 1) * phase t x / (x : ℂ) ^ 2)

private theorem norm_phase (t x : ℝ) : ‖phase t x‖ = 1 := by
  simp [phase, Complex.norm_exp, Complex.mul_re, Complex.mul_im]

private theorem phase_hasDerivAt (t : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (phase t) ((-((t : ℂ) * I)) * phase t x / (x : ℂ)) x := by
  have h := (((Real.hasDerivAt_log hx.ne').ofReal_comp).const_mul (-((t : ℂ) * I))).cexp
  convert h using 1
  · rfl
  · rw [Complex.ofReal_inv, div_eq_mul_inv]
    unfold phase
    ring

private theorem scale_hasDerivAt {x : ℝ} (hx : 1 < x) :
    HasDerivAt scale (dscale x) x := by
  have hx0 : 0 < x := by linarith
  have h := (((Real.hasDerivAt_log hx0.ne').inv (Real.log_pos hx).ne').ofReal_comp)
  convert h using 1
  · rfl
  · simp only [dscale, Complex.ofReal_inj]
    field_simp [(Real.log_pos hx).ne', hx0.ne']

private theorem weight_hasDerivAt (t : ℝ) {x : ℝ} (hx : 1 < x) :
    HasDerivAt (weight t) (dweight t x) x := by
  have hx0 : 0 < x := by linarith
  have hxC : (x : ℂ) ≠ 0 := by exact_mod_cast hx0.ne'
  have hpow : HasDerivAt (fun x : ℝ => phase t x / (x : ℂ))
      (((-((t : ℂ) * I)) - 1) * phase t x / (x : ℂ) ^ 2) x := by
    have h := (phase_hasDerivAt t hx0).div ((hasDerivAt_id x).ofReal_comp) hxC
    convert h using 1
    · rfl
    · simp only [id_eq, Complex.ofReal_one]
      field_simp [hxC]
  have h := (scale_hasDerivAt hx).mul hpow
  change HasDerivAt (fun y => scale y * (phase t y / (y : ℂ))) (dweight t x) x
  convert h using 1
  unfold dweight
  ring

private theorem dweight_continuousOn (t : ℝ) {a b : ℝ} (ha : 1 < a) :
    ContinuousOn (dweight t) (Icc a b) := by
  have hx : ∀ x ∈ Icc a b, 1 < x := fun _ hx => ha.trans_le hx.1
  have hl : ∀ x ∈ Icc a b, Real.log x ≠ 0 := fun x hx' => (Real.log_pos (hx x hx')).ne'
  have h0 : ∀ x ∈ Icc a b, x ≠ 0 := fun x hx' => by have := hx x hx'; linarith
  have hc0 : ∀ x ∈ Icc a b, (x : ℂ) ≠ 0 := fun x hx' => by exact_mod_cast h0 x hx'
  have hlog : ContinuousOn Real.log (Icc a b) := Real.continuousOn_log.mono fun x hx' => h0 x hx'
  have hscale : ContinuousOn scale (Icc a b) :=
    Complex.continuous_ofReal.comp_continuousOn (hlog.inv₀ hl)
  have hdscale : ContinuousOn dscale (Icc a b) :=
    Complex.continuous_ofReal.comp_continuousOn
      ((continuousOn_id.mul (hlog.pow 2)).inv₀
        (fun x hx' => mul_ne_zero (h0 x hx') (pow_ne_zero _ (hl x hx')))).neg
  have hcast : ContinuousOn (fun x : ℝ => (x : ℂ)) (Icc a b) :=
    Complex.continuous_ofReal.continuousOn
  have hph : ContinuousOn (phase t) (Icc a b) :=
    Complex.continuous_exp.comp_continuousOn
      (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hlog))
  exact (hdscale.mul (hph.div hcast hc0)).add
    (hscale.mul ((continuousOn_const.mul hph).div (hcast.pow 2)
      (fun x hx' => pow_ne_zero _ (hc0 x hx'))))

private def logPrime (k : ℕ) : ℂ := if k.Prime then (Real.log k : ℝ) else 0

private theorem sum_logPrime (x : ℝ) :
    (∑ k ∈ Icc 0 ⌊x⌋₊, logPrime k) = (Chebyshev.theta x : ℂ) := by
  rw [Chebyshev.theta_eq_sum_Icc, Complex.ofReal_sum, Finset.sum_filter]
  simp [logPrime]

/-- Exact Abel summation on `(a,b]` for the prime Dirichlet polynomial.
This is valid for all frequencies, independent of any prime estimate. -/
theorem prime_sum_eq_theta_abel (t : ℝ) {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) :
    (∑ p ∈ (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, phase t p / (p : ℂ)) =
      weight t b * (Chebyshev.theta b : ℂ) - weight t a * (Chebyshev.theta a : ℂ) -
        ∫ x in Set.Ioc a b, dweight t x * (Chebyshev.theta x : ℂ) := by
  have hD : ∀ x ∈ Set.Icc a b, HasDerivAt (weight t) (dweight t x) x :=
    fun x hx => weight_hasDerivAt t (ha.trans_le hx.1)
  have hint : IntegrableOn (deriv (weight t)) (Set.Icc a b) := by
    apply ((dweight_continuousOn t ha).integrableOn_Icc).congr_fun
    · intro x hx
      exact (hD x hx).deriv.symm
    · exact measurableSet_Icc
  have h := sum_mul_eq_sub_sub_integral_mul logPrime (by linarith : 0 ≤ a) hab
    (fun x hx => (hD x hx).differentiableAt) hint
  simp only [sum_logPrime] at h
  have he : (∫ x in Set.Ioc a b, deriv (weight t) x * (Chebyshev.theta x : ℂ)) =
      ∫ x in Set.Ioc a b, dweight t x * (Chebyshev.theta x : ℂ) := by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro x hx
    change deriv (weight t) x * _ = dweight t x * _
    rw [(hD x ⟨hx.1.le, hx.2⟩).deriv]
  rw [he] at h
  rw [Finset.sum_filter, ← h]
  apply Finset.sum_congr rfl
  intro p hp
  by_cases hprime : p.Prime
  · simp only [hprime, ite_true, logPrime, weight, scale, Complex.ofReal_inv]
    have hn : (Real.log p : ℂ) ≠ 0 := by
      exact_mod_cast (Real.log_pos (by exact_mod_cast hprime.one_lt : 1 < (p : ℝ))).ne'
    have hpC : (p : ℂ) ≠ 0 := by exact_mod_cast hprime.ne_zero
    field_simp [hn, hpC]
    rw [Complex.ofReal_natCast]
  · simp [hprime, logPrime]

private def primitive (t x : ℝ) : ℂ := phase t x / (-((t : ℂ) * I))

private theorem primitive_hasDerivAt {t x : ℝ} (ht : t ≠ 0) (hx : 0 < x) :
    HasDerivAt (primitive t) (phase t x / (x : ℂ)) x := by
  have hne : -((t : ℂ) * I) ≠ 0 :=
    neg_ne_zero.mpr (mul_ne_zero (by exact_mod_cast ht) I_ne_zero)
  have h := (phase_hasDerivAt t hx).div_const (-((t : ℂ) * I))
  convert h using 1
  · rfl
  · have hxC : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
    have htC : (t : ℂ) ≠ 0 := by exact_mod_cast ht
    field_simp [hne, hxC, htC, I_ne_zero]

private theorem norm_primitive {t x : ℝ} : ‖primitive t x‖ = |t|⁻¹ := by
  simp [primitive, norm_phase]

private theorem norm_scale {x : ℝ} (hx : 1 < x) : ‖scale x‖ = (Real.log x)⁻¹ := by
  simp [scale, abs_of_nonneg (Real.log_pos hx).le]

private theorem norm_dscale {x : ℝ} (hx : 1 < x) :
    ‖dscale x‖ = (x * Real.log x ^ 2)⁻¹ := by
  have hx0 : 0 ≤ x := by linarith
  rw [dscale, Complex.norm_real, Real.norm_eq_abs, abs_neg,
    abs_of_nonneg (by exact inv_nonneg.mpr (mul_nonneg hx0 (sq_nonneg _)))]

/-- Oscillation bounds the smooth main term of Abel summation. The explicit
interval-length term suffices on fixed-ratio intervals. -/
theorem norm_integral_weight_le {t a b : ℝ} (ht : t ≠ 0) (ha : 1 < a) (hab : a ≤ b) :
    ‖∫ x in a..b, weight t x‖ ≤
      2 * ((Real.log a)⁻¹ * |t|⁻¹) +
        ((a * Real.log a ^ 2)⁻¹ * |t|⁻¹) * (b - a) := by
  have hgt : ∀ x ∈ uIcc a b, 1 < x := by
    rw [uIcc_of_le hab]
    exact fun x hx => ha.trans_le hx.1
  have hpos : ∀ x ∈ uIcc a b, 0 < x := fun x hx => by
    have := hgt x hx
    linarith
  have hlog : ContinuousOn Real.log (uIcc a b) :=
    Real.continuousOn_log.mono (fun x hx => (hpos x hx).ne')
  have hph : ContinuousOn (phase t) (uIcc a b) := by
    intro x hx
    exact (phase_hasDerivAt t (hpos x hx)).continuousAt.continuousWithinAt
  have hf : ContinuousOn scale (uIcc a b) := by
    intro x hx
    exact (scale_hasDerivAt (hgt x hx)).continuousAt.continuousWithinAt
  have hp : ContinuousOn (primitive t) (uIcc a b) := by
    intro x hx
    exact (primitive_hasDerivAt ht (hpos x hx)).continuousAt.continuousWithinAt
  have hdf : ContinuousOn dscale (uIcc a b) :=
    Complex.continuous_ofReal.comp_continuousOn
      ((continuousOn_id.mul (hlog.pow 2)).inv₀ (fun x hx =>
        mul_ne_zero (hpos x hx).ne' (pow_ne_zero _ (Real.log_pos (hgt x hx)).ne'))).neg
  have hdp : ContinuousOn (fun x : ℝ => phase t x / (x : ℂ)) (uIcc a b) :=
    hph.div Complex.continuous_ofReal.continuousOn
      (fun x hx => by exact_mod_cast (hpos x hx).ne')
  have hsub : Ioo (min a b) (max a b) ⊆ uIcc a b := Ioo_subset_Icc_self
  have hEq := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    hf hp (fun x hx => scale_hasDerivAt (hgt x (hsub hx)))
    (fun x hx => primitive_hasDerivAt ht (hpos x (hsub hx)))
    hdf.intervalIntegrable hdp.intervalIntegrable
  change (∫ x in a..b, weight t x) = scale b * primitive t b - scale a * primitive t a -
      ∫ x in a..b, dscale x * primitive t x at hEq
  have hb : 1 < b := ha.trans_le hab
  have hale : 0 < Real.log a := Real.log_pos ha
  have hbnd : ‖scale b * primitive t b‖ ≤ (Real.log a)⁻¹ * |t|⁻¹ := by
    rw [norm_mul, norm_scale hb, norm_primitive]
    exact mul_le_mul_of_nonneg_right
      (inv_anti₀ hale (Real.log_le_log (by linarith) hab)) (by positivity)
  have habs : ‖scale a * primitive t a‖ = (Real.log a)⁻¹ * |t|⁻¹ := by
    rw [norm_mul, norm_scale ha, norm_primitive]
  have hint : ‖∫ x in a..b, dscale x * primitive t x‖ ≤
      ((a * Real.log a ^ 2)⁻¹ * |t|⁻¹) * (b - a) := by
    rw [← abs_of_nonneg (sub_nonneg.mpr hab)]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro x hx
    rw [uIoc_of_le hab] at hx
    have hax := hx.1.le
    have hx' := ha.trans_le hax
    rw [norm_mul, norm_dscale hx', norm_primitive]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply inv_anti₀ (by positivity)
    exact mul_le_mul hax
      (pow_le_pow_left₀ hale.le (Real.log_le_log (by linarith) hax) 2)
      (by positivity) (by linarith)
  rw [hEq]
  refine (norm_sub_le _ _).trans ?_
  have hpair := (norm_sub_le (scale b * primitive t b) (scale a * primitive t a)).trans
    (add_le_add hbnd habs.le)
  linarith

/-- Bound for the derivative weight in the Chebyshev error integral. -/
theorem norm_dweight_le (t : ℝ) {x : ℝ} (hx : 1 < x) (hl : 1 ≤ Real.log x) :
    ‖dweight t x‖ ≤ (2 + |t|) / (x ^ 2 * Real.log x) := by
  have hx0 : 0 < x := by linarith
  have hl0 : 0 < Real.log x := by linarith
  have hterm : ‖-((t : ℂ) * I) - 1‖ ≤ |t| + 1 := by
    refine (norm_sub_le _ _).trans ?_
    simp
  have h₁ : ‖dscale x * (phase t x / (x : ℂ))‖ ≤ 1 / (x ^ 2 * Real.log x) := by
    rw [norm_mul, norm_dscale hx, norm_div, norm_phase, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hx0]
    have hc : (Real.log x)⁻¹ ≤ 1 := by simpa using inv_anti₀ (by norm_num : (0 : ℝ) < 1) hl
    calc
      _ = (1 / (x ^ 2 * Real.log x)) * (Real.log x)⁻¹ := by field_simp
      _ ≤ _ := by
        simpa using mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ 1 / (x ^ 2 * Real.log x))
  have h₂ : ‖scale x * ((-((t : ℂ) * I) - 1) * phase t x / (x : ℂ) ^ 2)‖ ≤
      (|t| + 1) / (x ^ 2 * Real.log x) := by
    rw [norm_mul, norm_scale hx, norm_div, norm_mul, norm_phase, mul_one, norm_pow,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx0]
    calc
      _ ≤ (Real.log x)⁻¹ * ((|t| + 1) / x ^ 2) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hterm (by positivity)) (by positivity)
      _ = _ := by field_simp
  unfold dweight
  refine (norm_add_le _ _).trans ((add_le_add h₁ h₂).trans_eq ?_)
  rw [← add_div]
  ring_nf

/-- The prime polynomial is the smooth oscillatory integral plus the
endpoint and integral terms involving only the Chebyshev remainder. -/
theorem prime_sum_eq_main_add_error (t : ℝ) {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) :
    (∑ p ∈ (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, phase t p / (p : ℂ)) =
      (∫ x in a..b, weight t x) +
        (weight t b * ((Chebyshev.theta b : ℂ) - b) -
          weight t a * ((Chebyshev.theta a : ℂ) - a)) -
        ∫ x in a..b, dweight t x * ((Chebyshev.theta x : ℂ) - x) := by
  have hgt : ∀ x ∈ uIcc a b, 1 < x := by
    rw [uIcc_of_le hab]
    exact fun x hx => ha.trans_le hx.1
  have hd : ContinuousOn (dweight t) (uIcc a b) := by
    rw [uIcc_of_le hab]
    exact dweight_continuousOn t ha
  have hw : ContinuousOn (weight t) (uIcc a b) := by
    intro x hx
    exact (weight_hasDerivAt t (hgt x hx)).continuousAt.continuousWithinAt
  have hx : ContinuousOn (fun x : ℝ => (x : ℂ)) (uIcc a b) :=
    Complex.continuous_ofReal.continuousOn
  have h₁ : IntervalIntegrable (fun x : ℝ => dweight t x * (x : ℂ)) volume a b :=
    (hd.mul hx).intervalIntegrable
  have hθ : IntervalIntegrable (fun x : ℝ => (Chebyshev.theta x : ℂ)) volume a b := by
    have hreal : IntervalIntegrable Chebyshev.theta volume a b :=
      Chebyshev.theta_mono.intervalIntegrable
    exact ⟨Complex.ofRealCLM.integrable_comp hreal.1,
      Complex.ofRealCLM.integrable_comp hreal.2⟩
  have h₂ := hθ.continuousOn_mul hd
  have hsub : Set.Ioo (min a b) (max a b) ⊆ uIcc a b := Ioo_subset_Icc_self
  have hp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    hx hw
    (fun x _ => by simpa using (hasDerivAt_id x).ofReal_comp)
    (fun x hmem => weight_hasDerivAt t (hgt x (hsub hmem)))
    (intervalIntegrable_const (c := (1 : ℂ))) hd.intervalIntegrable
  have hp' : (∫ x in a..b, dweight t x * (x : ℂ)) =
      (b : ℂ) * weight t b - (a : ℂ) * weight t a - ∫ x in a..b, weight t x := by
    simpa only [mul_comm, one_mul] using hp
  rw [prime_sum_eq_theta_abel t ha hab, ← intervalIntegral.integral_of_le hab]
  simp_rw [mul_sub]
  rw [intervalIntegral.integral_sub h₂ h₁, hp']
  ring

private theorem norm_weight_le (t : ℝ) {a x : ℝ} (ha : 1 < a) (hax : a ≤ x) :
    ‖weight t x‖ ≤ (a * Real.log a)⁻¹ := by
  have ha0 : 0 < a := by linarith
  have hla : 0 < Real.log a := Real.log_pos ha
  have hlog := Real.log_le_log (by linarith : 0 < a) hax
  have hx0 : 0 < x := by linarith
  rw [weight, norm_mul, norm_scale (ha.trans_le hax), norm_div, norm_phase,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx0, one_div, ← mul_inv]
  apply inv_anti₀ (by positivity)
  rw [mul_comm (Real.log x)]
  exact mul_le_mul hax hlog (Real.log_pos ha).le hx0.le

/-- A quantitative Abel bound from a uniform Chebyshev error `E` on
`[a,b]`, with all contributions displayed separately. -/
theorem norm_prime_sum_le_of_theta_error {t a b E : ℝ} (ht : t ≠ 0)
    (ha : 1 < a) (hab : a ≤ b) (hl : 1 ≤ Real.log a)
    (hθ : ∀ x ∈ Set.Icc a b, |Chebyshev.theta x - x| ≤ E) :
    ‖∑ p ∈ (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, phase t p / (p : ℂ)‖ ≤
      2 * ((Real.log a)⁻¹ * |t|⁻¹) +
        ((a * Real.log a ^ 2)⁻¹ * |t|⁻¹) * (b - a) +
        (2 * (a * Real.log a)⁻¹ + (2 + |t|) / (a ^ 2 * Real.log a) * (b - a)) * E := by
  let err : ℝ → ℂ := fun x => (Chebyshev.theta x : ℂ) - x
  have hErr (x : ℝ) (hx : x ∈ Set.Icc a b) : ‖err x‖ ≤ E := by
    simpa only [err, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] using hθ x hx
  have he (x : ℝ) (hx : x ∈ Set.Icc a b) :
      ‖weight t x * err x‖ ≤ (a * Real.log a)⁻¹ * E := by
    rw [norm_mul]
    exact mul_le_mul (norm_weight_le t ha hx.1) (hErr x hx) (norm_nonneg _) (by positivity)
  have hin : ‖∫ x in a..b, dweight t x * err x‖ ≤
      (((2 + |t|) / (a ^ 2 * Real.log a)) * E) * (b - a) := by
    rw [← abs_of_nonneg (sub_nonneg.mpr hab)]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro x hx
    rw [uIoc_of_le hab] at hx
    have hAX := hx.1.le
    have hlog := Real.log_le_log (by linarith : 0 < a) hAX
    have hD := norm_dweight_le t (ha.trans_le hAX) (hl.trans hlog)
    have hbnd : (2 + |t|) / (x ^ 2 * Real.log x) ≤ (2 + |t|) / (a ^ 2 * Real.log a) := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      exact mul_le_mul (pow_le_pow_left₀ (by positivity) hAX 2) hlog (by positivity) (by positivity)
    rw [norm_mul]
    exact mul_le_mul (hD.trans hbnd) (hErr _ ⟨hAX, hx.2⟩) (norm_nonneg _) (by positivity)
  rw [prime_sum_eq_main_add_error t ha hab]
  change ‖(∫ x in a..b, weight t x) +
      (weight t b * err b - weight t a * err a) -
      ∫ x in a..b, dweight t x * err x‖ ≤ _
  refine (norm_sub_le _ _).trans ?_
  have hEnds := (norm_sub_le (weight t b * err b) (weight t a * err a)).trans
    (add_le_add (he b ⟨hab, le_rfl⟩) (he a ⟨le_rfl, hab⟩))
  have hMain := norm_integral_weight_le ht ha hab
  have h := (norm_add_le (∫ x in a..b, weight t x)
    (weight t b * err b - weight t a * err a)).trans (add_le_add hMain hEnds)
  linarith [show
    (2 * (a * Real.log a)⁻¹ + (2 + |t|) / (a ^ 2 * Real.log a) * (b - a)) * E =
    (a * Real.log a)⁻¹ * E + (a * Real.log a)⁻¹ * E +
      (((2 + |t|) / (a ^ 2 * Real.log a)) * E) * (b - a) by ring]

/-- On a fixed-ratio interval, the quantitative prime number theorem gives
the needed log-four saving throughout any fixed logarithmic frequency band. -/
theorem norm_prime_sum_le_on_log_band {t a b K C : ℝ} (B : ℕ)
    (ha : 1 < a) (hab : a ≤ b) (hK : 0 ≤ K) (hbK : b ≤ K * a)
    (hC : 0 ≤ C) (hl : 1 ≤ Real.log a)
    (htl : Real.log a ^ 3 ≤ |t|) (htu : |t| ≤ Real.log a ^ B)
    (hθ : ∀ x ∈ Set.Icc a b,
      |Chebyshev.theta x - x| ≤ C * x / Real.log x ^ (B + 3)) :
    ‖∑ p ∈ (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, phase t p / (p : ℂ)‖ ≤
      (2 + K + (2 + 3 * K) * C * K) / Real.log a ^ 4 := by
  set L := Real.log a with hL
  have hL0 : 0 < L := by linarith
  have ha0 : 0 < a := by linarith
  have hb0 : 0 ≤ b := by linarith
  have ht0 : 0 < |t| := (pow_pos hL0 3).trans_le htl
  have ht : t ≠ 0 := abs_pos.mp ht0
  have hlen : b - a ≤ K * a := by linarith
  have hbnd : ∀ x ∈ Set.Icc a b, |Chebyshev.theta x - x| ≤ C * b / L ^ (B + 3) := by
    intro x hx
    refine (hθ x hx).trans ?_
    have hlog := Real.log_le_log ha0 hx.1
    exact div_le_div₀ (by positivity)
      (mul_le_mul_of_nonneg_left hx.2 hC)
      (by positivity) (pow_le_pow_left₀ hL0.le hlog _)
  have hmain := norm_prime_sum_le_of_theta_error ht ha hab hl hbnd
  apply hmain.trans
  have hInv : |t|⁻¹ ≤ (L ^ 3)⁻¹ := inv_anti₀ (pow_pos hL0 3) htl
  have hLinv : L⁻¹ ≤ 1 := by simpa using inv_anti₀ (show (0 : ℝ) < 1 by norm_num) hl
  have hMain₁ : 2 * (L⁻¹ * |t|⁻¹) ≤ 2 / L ^ 4 := by
    calc
      _ ≤ 2 * (L⁻¹ * (L ^ 3)⁻¹) := by gcongr
      _ = _ := by field_simp
  have hMain₂ : ((a * L ^ 2)⁻¹ * |t|⁻¹) * (b - a) ≤ K / L ^ 4 := by
    calc
      _ ≤ ((a * L ^ 2)⁻¹ * (L ^ 3)⁻¹) * (K * a) := by gcongr
      _ = (K / L ^ 4) * L⁻¹ := by field_simp
      _ ≤ _ := by simpa using mul_le_mul_of_nonneg_left hLinv (show 0 ≤ K / L ^ 4 by positivity)
  have hB : 1 ≤ L ^ B := one_le_pow₀ hl
  have hFreq : 2 + |t| ≤ 3 * L ^ B := by linarith
  have hEnd : 2 * (a * L)⁻¹ ≤ 2 * L ^ B / (a * L) := by
    calc
      _ = 2 / (a * L) := by ring
      _ ≤ _ := div_le_div_of_nonneg_right (by linarith) (by positivity)
  have hInt : (2 + |t|) / (a ^ 2 * L) * (b - a) ≤ 3 * K * L ^ B / (a * L) := by
    calc
      _ ≤ (3 * L ^ B) / (a ^ 2 * L) * (K * a) := by gcongr
      _ = _ := by field_simp
  have hErr : (2 * (a * L)⁻¹ + (2 + |t|) / (a ^ 2 * L) * (b - a)) *
      (C * b / L ^ (B + 3)) ≤ (2 + 3 * K) * C * K / L ^ 4 := by
    calc
      _ ≤ (2 * L ^ B / (a * L) + 3 * K * L ^ B / (a * L)) *
          (C * (K * a) / L ^ (B + 3)) := by
        exact mul_le_mul (add_le_add hEnd hInt) (by gcongr) (by positivity) (by positivity)
      _ = _ := by rw [pow_add]; field_simp
  linarith [show (2 + K + (2 + 3 * K) * C * K) / L ^ 4 =
    2 / L ^ 4 + K / L ^ 4 + (2 + 3 * K) * C * K / L ^ 4 by ring]


private theorem prefix_eq (f : ℕ → ℂ) (a x : ℝ) :
    (∑ k ∈ Finset.Icc 0 ⌊x⌋₊, if ⌊a⌋₊ < k then f k else 0) =
      ∑ k ∈ Finset.Ioc ⌊a⌋₊ ⌊x⌋₊, f k := by
  rw [← Finset.sum_filter]
  congr 1
  ext k
  simp only [mem_filter, Finset.mem_Icc, Finset.mem_Ioc, Nat.zero_le, true_and]
  exact and_comm

/-- Uniform control on all prefixes with log-weighted coefficients gives
control of the unweighted prime polynomial, gaining a factor of log. -/
theorem norm_prime_sum_le_of_weighted_prefix {t a b E : ℝ}
    (ha : 1 < a) (hab : a ≤ b) (hb : b ≤ 2 * a) (hl : 1 ≤ Real.log a)
    (hE : 0 ≤ E)
    (hprefix : ∀ x ∈ Set.Icc a b,
      ‖∑ p ∈ (Finset.Ioc ⌊a⌋₊ ⌊x⌋₊).filter Nat.Prime,
          (Real.log p : ℂ) * (phase t p / (p : ℂ))‖ ≤ E) :
    ‖∑ p ∈ (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime,
        phase t p / (p : ℂ)‖ ≤ 2 * E / Real.log a := by
  let f (k : ℕ) : ℂ := if k.Prime then (Real.log k : ℂ) * (phase t k / (k : ℂ)) else 0
  let g (k : ℕ) : ℂ := if ⌊a⌋₊ < k then f k else 0
  let S (x : ℝ) : ℂ := ∑ k ∈ Finset.Ioc ⌊a⌋₊ ⌊x⌋₊, f k
  have ha0 : 0 < a := by linarith
  have hl0 : 0 < Real.log a := by linarith
  have hD : ∀ x ∈ Set.Icc a b, HasDerivAt scale (dscale x) x :=
    fun x hx => scale_hasDerivAt (ha.trans_le hx.1)
  have hint : IntegrableOn (deriv scale) (Set.Icc a b) := by
    have hx : ∀ x ∈ Set.Icc a b, 0 < x := fun x hx => ha0.trans_le hx.1
    have hc : ContinuousOn dscale (Set.Icc a b) :=
      Complex.continuous_ofReal.comp_continuousOn
        ((continuousOn_id.mul ((Real.continuousOn_log.mono
          (fun x hx' => (hx x hx').ne')).pow 2)).inv₀
            (fun x hx' => mul_ne_zero (hx x hx').ne'
              (pow_ne_zero _ (Real.log_pos (ha.trans_le hx'.1)).ne'))).neg
    exact hc.integrableOn_Icc.congr_fun (fun x hx => (hD x hx).deriv.symm) measurableSet_Icc
  have hAb := sum_mul_eq_sub_sub_integral_mul g ha0.le hab
    (fun x hx => (hD x hx).differentiableAt) hint
  have hS (x : ℝ) : (∑ k ∈ Finset.Icc 0 ⌊x⌋₊, g k) = S x := prefix_eq f a x
  simp only [hS, S, Finset.Ioc_eq_empty_of_le le_rfl, sum_empty, mul_zero, sub_zero] at hAb
  have he : (∫ x in Set.Ioc a b, deriv scale x * S x) =
      ∫ x in Set.Ioc a b, dscale x * S x := by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro x hx
    change deriv scale x * _ = dscale x * _
    rw [(hD x ⟨hx.1.le, hx.2⟩).deriv]
  have hleft : (∑ k ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, scale (k : ℝ) * g k) =
      ∑ p ∈ (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, phase t p / (p : ℂ) := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro k hk
    simp only [g, ite_eq_left (Finset.mem_Ioc.mp hk).1, f]
    split_ifs with hp
    · have hlog : (Real.log k : ℂ) ≠ 0 := by
        exact_mod_cast (Real.log_pos (by exact_mod_cast hp.one_lt : 1 < (k : ℝ))).ne'
      rw [scale, Complex.ofReal_inv, ← mul_assoc, inv_mul_cancel₀ hlog, one_mul]
    · rw [mul_zero]
  have hSle (x : ℝ) (hx : x ∈ Set.Icc a b) : ‖S x‖ ≤ E := by
    simpa only [Finset.sum_filter, S, f] using hprefix x hx
  change _ = scale b * S b - _ at hAb
  rw [he, hleft] at hAb
  rw [hAb, ← intervalIntegral.integral_of_le hab]
  have hterm : ‖scale b * S b‖ ≤ (Real.log a)⁻¹ * E := by
    rw [norm_mul, norm_scale (ha.trans_le hab)]
    exact mul_le_mul (inv_anti₀ hl0 (Real.log_le_log ha0 hab))
      (hSle b ⟨hab, le_rfl⟩) (norm_nonneg _) (by positivity)
  have hI : ‖∫ x in a..b, dscale x * S x‖ ≤
      ((a * Real.log a ^ 2)⁻¹ * E) * (b - a) := by
    rw [← abs_of_nonneg (sub_nonneg.mpr hab)]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro x hx
    rw [uIoc_of_le hab] at hx
    have hax := hx.1.le
    have hlog := Real.log_le_log ha0 hax
    have hbound := inv_anti₀ (show 0 < a * Real.log a ^ 2 by positivity)
      (mul_le_mul hax (pow_le_pow_left₀ hl0.le hlog 2) (by positivity)
        (ha0.le.trans hax))
    rw [norm_mul, norm_dscale (ha.trans_le hax)]
    exact mul_le_mul hbound (hSle x ⟨hax, hx.2⟩) (norm_nonneg _) (by positivity)
  have hI' : ((a * Real.log a ^ 2)⁻¹ * E) * (b - a) ≤ (Real.log a)⁻¹ * E := by
    calc
      _ ≤ ((a * Real.log a ^ 2)⁻¹ * E) * a :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = (Real.log a ^ 2)⁻¹ * E := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (inv_anti₀ hl0 (by nlinarith [sq_nonneg (Real.log a - 1)])) hE
  exact (norm_sub_le _ _).trans ((add_le_add hterm (hI.trans hI')).trans_eq (by ring))


/-- Normalized von Mangoldt sum on the half-open interval `(a,x]`. -/
def mangoldtPrefix (t a x : ℝ) : ℂ :=
  ∑ n ∈ Finset.Ioc ⌊a⌋₊ ⌊x⌋₊,
    (ArithmeticFunction.vonMangoldt n : ℂ) * (phase t n / (n : ℂ))

/-- Removing nonprimes costs at most the Chebyshev prime-power tail
divided by the left endpoint, uniformly in the frequency. -/
theorem norm_weighted_prime_prefix_le {t a x : ℝ} (ha : 0 < a) :
    ‖∑ p ∈ (Finset.Ioc ⌊a⌋₊ ⌊x⌋₊).filter Nat.Prime,
      (Real.log p : ℂ) * (phase t p / (p : ℂ))‖ ≤
        ‖mangoldtPrefix t a x‖ + (Chebyshev.psi x - Chebyshev.theta x) / a := by
  let f (n : ℕ) : ℂ := (ArithmeticFunction.vonMangoldt n : ℂ) * (phase t n / (n : ℂ))
  let S := Finset.Ioc ⌊a⌋₊ ⌊x⌋₊
  have hsplit : (∑ p ∈ S.filter Nat.Prime, (Real.log p : ℂ) * (phase t p / (p : ℂ))) =
      mangoldtPrefix t a x - ∑ n ∈ S.filter (fun n => ¬n.Prime), f n := by
    rw [eq_sub_iff_add_eq]
    change _ + _ = ∑ n ∈ S, f n
    rw [← Finset.sum_filter_add_sum_filter_not S Nat.Prime]
    congr 1
    apply Finset.sum_congr rfl
    intro n hn
    dsimp only [f]
    rw [ArithmeticFunction.vonMangoldt_apply_prime (mem_filter.mp hn).2]
  rw [hsplit]
  apply (norm_sub_le _ _).trans
  apply add_le_add_right
  have hterm (n : ℕ) (hn : n ∈ S.filter (fun n => ¬n.Prime)) :
      ‖f n‖ ≤ ArithmeticFunction.vonMangoldt n / a := by
    have han : a < (n : ℝ) := (Nat.floor_lt ha.le).mp (Finset.mem_Ioc.mp (mem_filter.mp hn).1).1
    simp only [f, norm_mul, norm_div, norm_phase, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (ArithmeticFunction.vonMangoldt_nonneg : 0 ≤ ArithmeticFunction.vonMangoldt n),
      Complex.norm_natCast, one_div]
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ ha han.le)
      ArithmeticFunction.vonMangoldt_nonneg
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
  rw [← Finset.sum_div, Chebyshev.psi_sub_theta_eq_sum_not_prime]
  apply div_le_div_of_nonneg_right _ ha.le
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ =>
    ArithmeticFunction.vonMangoldt_nonneg)
  intro n hn
  obtain ⟨hn, hnP⟩ := mem_filter.mp hn
  obtain ⟨hnl, hnr⟩ := Finset.mem_Ioc.mp hn
  exact mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, hnr⟩, hnP⟩

/-- The power tail is negligible on dyadic intervals, so log-cubed
bounds for these normalized Mangoldt prefixes imply a log-four bound
for the desired prime polynomial. No restriction on the frequency
is needed in this transfer itself. -/
theorem eventually_norm_prime_sum_le_of_mangoldt_prefix :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ a : ℝ in Filter.atTop, ∀ b t C : ℝ,
      a ≤ b → b ≤ 2 * a → 0 ≤ C →
      (∀ x ∈ Set.Icc a b, ‖mangoldtPrefix t a x‖ ≤ C / Real.log a ^ 3) →
      ‖∑ p ∈ (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, phase t p / (p : ℂ)‖ ≤
        2 * (C + D) / Real.log a ^ 4 := by
  obtain ⟨K, hK⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  let D := 2 * max K 0
  refine ⟨D, by dsimp [D]; positivity, ?_⟩
  have hsmall : ∀ᶠ a : ℝ in Filter.atTop, Real.log a ^ 3 ≤ √a := by
    have h := (isLittleO_log_rpow_rpow_atTop (3 : ℝ)
      (show 0 < (1 / 2 : ℝ) by norm_num)).bound (show (0 : ℝ) < 1 by norm_num)
    filter_upwards [h, Filter.eventually_ge_atTop (1 : ℝ)] with a ha ha1
    simp only [one_mul] at ha
    rw [Real.sqrt_eq_rpow]
    have hl : 0 ≤ Real.log a := Real.log_nonneg ha1
    have hh : Real.log a ^ (3 : ℝ) = Real.log a ^ (3 : ℕ) := by
      exact_mod_cast Real.rpow_natCast (Real.log a) 3
    rw [hh, Real.norm_of_nonneg (pow_nonneg hl _),
      Real.norm_of_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ a) _)] at ha
    exact ha
  have hlog : ∀ᶠ a : ℝ in Filter.atTop, 1 ≤ Real.log a :=
    (Filter.tendsto_atTop.1 Real.tendsto_log_atTop) _
  filter_upwards [hsmall, hlog, Filter.eventually_ge_atTop (2 : ℝ)] with a hsmall hl ha2
  intro b t C hab hb hC hprefix
  have ha : 1 < a := by linarith
  have ha0 : 0 < a := by linarith
  have hl0 : 0 < Real.log a := by linarith
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hs (x : ℝ) (hx : x ∈ Set.Icc a b) : √x ≤ 2 * √a := by
    have hh : x ≤ 4 * a := by linarith [hx.2]
    calc
      _ ≤ √(4 * a) := Real.sqrt_le_sqrt hh
      _ = _ := by rw [Real.sqrt_mul (by norm_num : 0 ≤ (4 : ℝ))]; norm_num
  have htail (x : ℝ) (hx : x ∈ Set.Icc a b) :
      (Chebyshev.psi x - Chebyshev.theta x) / a ≤ D / Real.log a ^ 3 := by
    have hh : Chebyshev.psi x - Chebyshev.theta x ≤ D * √a := by
      refine (hK x).trans ?_
      calc
        _ ≤ max K 0 * √x := mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)
        _ ≤ max K 0 * (2 * √a) := mul_le_mul_of_nonneg_left (hs x hx) (le_max_right _ _)
        _ = _ := by dsimp [D]; ring
    calc
      _ ≤ D * √a / a := div_le_div_of_nonneg_right hh ha0.le
      _ = D / √a := by
        have hsa := Real.sq_sqrt ha0.le
        have hpos := Real.sqrt_pos.2 ha0
        field_simp
        nlinarith
      _ ≤ _ := div_le_div_of_nonneg_left hD (by positivity) hsmall
  have hp (x : ℝ) (hx : x ∈ Set.Icc a b) :
      ‖∑ p ∈ (Finset.Ioc ⌊a⌋₊ ⌊x⌋₊).filter Nat.Prime,
        (Real.log p : ℂ) * (phase t p / (p : ℂ))‖ ≤ (C + D) / Real.log a ^ 3 := by
    rw [add_div]
    exact (norm_weighted_prime_prefix_le ha0).trans (add_le_add (hprefix x hx) (htail x hx))
  refine (norm_prime_sum_le_of_weighted_prefix ha hab hb hl (div_nonneg (add_nonneg hC hD) (by positivity)) hp).trans_eq ?_
  field_simp

end Erdos430Sqrt.PrimeAbel

#print axioms Erdos430Sqrt.PrimeAbel.prime_sum_eq_theta_abel

#print axioms Erdos430Sqrt.PrimeAbel.norm_integral_weight_le

#print axioms Erdos430Sqrt.PrimeAbel.norm_dweight_le

#print axioms Erdos430Sqrt.PrimeAbel.prime_sum_eq_main_add_error

#print axioms Erdos430Sqrt.PrimeAbel.norm_prime_sum_le_of_theta_error

#print axioms Erdos430Sqrt.PrimeAbel.norm_prime_sum_le_on_log_band

#print axioms Erdos430Sqrt.PrimeAbel.norm_prime_sum_le_of_weighted_prefix

#print axioms Erdos430Sqrt.PrimeAbel.norm_weighted_prime_prefix_le
#print axioms Erdos430Sqrt.PrimeAbel.eventually_norm_prime_sum_le_of_mangoldt_prefix
