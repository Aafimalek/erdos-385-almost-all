module

public import PrimeAbel
public import Mathlib.Analysis.Calculus.DSlope

@[expose] public section

open Finset Filter

noncomputable section

namespace Erdos430Sqrt.PerronRamp

/-- Linear cutoff: 1 up to the endpoint, 0 past the multiplicative ramp. -/
def cutoff (δ x y : ℝ) : ℝ :=
  max 0 (min 1 ((1 + δ - y / x) / δ))

theorem cutoff_nonneg (δ x y : ℝ) : 0 ≤ cutoff δ x y :=
  le_max_left _ _

theorem cutoff_le_one (δ x y : ℝ) : cutoff δ x y ≤ 1 :=
  max_le (by norm_num) (min_le_left _ _)

theorem cutoff_eq_one {δ x y : ℝ} (hδ : 0 < δ) (hx : 0 < x) (hy : y ≤ x) :
    cutoff δ x y = 1 := by
  unfold cutoff
  rw [min_eq_left, max_eq_right (by norm_num)]
  have h : y / x ≤ 1 := (div_le_iff₀ hx).2 (by simpa using hy)
  exact (le_div_iff₀ hδ).2 (by linarith)

theorem cutoff_eq_zero {δ x y : ℝ} (hδ : 0 < δ) (hx : 0 < x)
    (hy : (1 + δ) * x ≤ y) : cutoff δ x y = 0 := by
  unfold cutoff
  apply max_eq_left
  exact (min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr ((le_div_iff₀ hx).2 hy)) hδ.le)

/-- Express the ramp as a difference of the two triangular weights in
the integrated Perron formula. -/
theorem cutoff_eq_triangular {δ x y : ℝ} (hδ : 0 < δ) (hx : 0 < x) :
    cutoff δ x y =
      ((1 + δ) * max 0 (1 - y / ((1 + δ) * x)) - max 0 (1 - y / x)) / δ := by
  have hD : 0 < 1 + δ := by linarith
  have hDx := mul_pos hD hx
  have he : (1 + δ) * (1 - y / ((1 + δ) * x)) = 1 + δ - y / x := by
    field_simp
  by_cases hy : y ≤ x
  · rw [cutoff_eq_one hδ hx hy, max_eq_right, max_eq_right, he]
    · field_simp; ring
    · apply sub_nonneg.mpr
      exact (div_le_iff₀ hx).2 (by simpa using hy)
    · apply sub_nonneg.mpr
      apply (div_le_iff₀ hDx).2
      have hh := mul_pos hδ hx
      nlinarith
  · have hy' : x ≤ y := (lt_of_not_ge hy).le
    have hzero : 1 - y / x ≤ 0 := by
      have h := (le_div_iff₀ hx).2 (show 1 * x ≤ y by simpa using hy')
      linarith
    rw [max_eq_left hzero, sub_zero]
    unfold cutoff
    have hh : (1 + δ - y / x) / δ ≤ 1 := (div_le_iff₀ hδ).2 (by linarith)
    rw [min_eq_right hh, ← he, mul_max_of_nonneg _ _ hD.le, mul_zero]
    simpa only [zero_div] using
      (max_div_div_right hδ.le 0 ((1 + δ) * (1 - y / ((1 + δ) * x))))

def coeff (t : ℝ) (n : ℕ) : ℂ :=
  (ArithmeticFunction.vonMangoldt n : ℂ) * (PrimeAbel.phase t n / (n : ℂ))

def sharpPrefix (t x : ℝ) : ℂ := ∑ n ∈ Ioc 0 ⌊x⌋₊, coeff t n

def smoothPrefix (t δ x : ℝ) : ℂ :=
  ∑ n ∈ Ioc 0 ⌊(1 + δ) * x⌋₊, coeff t n * (cutoff δ x n : ℂ)

/-- The exact endpoint error lives only on the finitely many integers
strictly past the sharp cutoff and before the end of the ramp. -/
theorem smoothPrefix_sub_sharpPrefix {δ x : ℝ} (t : ℝ) (hδ : 0 < δ) (hx : 0 < x) :
    smoothPrefix t δ x - sharpPrefix t x =
      ∑ n ∈ Ioc ⌊x⌋₊ ⌊(1 + δ) * x⌋₊, coeff t n * (cutoff δ x n : ℂ) := by
  have hle : x ≤ (1 + δ) * x := by nlinarith [mul_pos hδ hx]
  unfold smoothPrefix sharpPrefix
  rw [← Ioc_union_Ioc_eq_Ioc (Nat.zero_le ⌊x⌋₊) (Nat.floor_le_floor hle),
    sum_union (Ioc_disjoint_Ioc_of_le le_rfl)]
  have he : (∑ n ∈ Ioc 0 ⌊x⌋₊, coeff t n * (cutoff δ x n : ℂ)) =
      ∑ n ∈ Ioc 0 ⌊x⌋₊, coeff t n := by
    apply sum_congr rfl
    intro n hn
    rw [cutoff_eq_one hδ hx ((Nat.le_floor_iff hx.le).1 (mem_Ioc.mp hn).2),
      Complex.ofReal_one, mul_one]
  rw [he]
  abel

/-- The smoothing error is frequency-independent, including nonintegral endpoints. -/
theorem norm_smoothPrefix_sub_sharpPrefix {δ x : ℝ} (t : ℝ)
    (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hx₁ : 1 ≤ x) :
    ‖smoothPrefix t δ x - sharpPrefix t x‖ ≤ (δ + 1 / x) * Real.log (2 * x) := by
  have hx : 0 < x := zero_lt_one.trans_le hx₁
  rw [smoothPrefix_sub_sharpPrefix t hδ hx]
  let s := Ioc ⌊x⌋₊ ⌊(1 + δ) * x⌋₊
  have hend : (1 + δ) * x ≤ 2 * x :=
    mul_le_mul_of_nonneg_right (by linarith) hx.le
  have hlog : 0 ≤ Real.log (2 * x) := Real.log_nonneg (by linarith)
  have hpure (y : ℝ) : ‖PrimeAbel.phase t y‖ = 1 := by
    simp [PrimeAbel.phase, Complex.norm_exp, Complex.mul_re, Complex.mul_im]
  have ht (n : ℕ) (hn : n ∈ s) :
      ‖coeff t n * (cutoff δ x n : ℂ)‖ ≤ Real.log (2 * x) / x := by
    have hxn : x < (n : ℝ) := (Nat.floor_lt hx.le).1 (mem_Ioc.mp hn).1
    have hn0 := hx.trans hxn
    have hny : (n : ℝ) ≤ (1 + δ) * x :=
      (Nat.le_floor_iff (by positivity)).1 (mem_Ioc.mp hn).2
    have hph : ‖PrimeAbel.phase t n‖ = 1 := hpure n
    simp only [coeff, norm_mul, norm_div, hph, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (cutoff_nonneg δ x n),
      abs_of_nonneg (ArithmeticFunction.vonMangoldt_nonneg :
        0 ≤ ArithmeticFunction.vonMangoldt n), Complex.norm_natCast]
    calc
      _ ≤ ArithmeticFunction.vonMangoldt n * (1 / (n : ℝ)) * 1 :=
        mul_le_mul_of_nonneg_left (cutoff_le_one δ x n) (by positivity)
      _ = ArithmeticFunction.vonMangoldt n / n := by ring
      _ ≤ _ := div_le_div₀ hlog (ArithmeticFunction.vonMangoldt_le_log.trans
        (Real.log_le_log hn0 (hny.trans hend))) hx hxn.le
  have hle : ⌊x⌋₊ ≤ ⌊(1 + δ) * x⌋₊ :=
    Nat.floor_le_floor (by nlinarith [mul_pos hδ hx])
  have hcard : (s.card : ℝ) ≤ δ * x + 1 := by
    simp only [s, Nat.card_Ioc, Nat.cast_sub hle]
    linarith [Nat.floor_le (show 0 ≤ (1 + δ) * x by positivity),
      Nat.lt_floor_add_one x]
  calc
    _ ≤ ∑ n ∈ s, ‖coeff t n * (cutoff δ x n : ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ _n ∈ s, Real.log (2 * x) / x := sum_le_sum ht
    _ = (s.card : ℝ) * (Real.log (2 * x) / x) := by simp
    _ ≤ (δ * x + 1) * (Real.log (2 * x) / x) :=
      mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = (δ + 1 / x) * Real.log (2 * x) := by field_simp

/-- The sharp prefix difference is exactly the half-open Mangoldt sum
used by the Erdős Fourier estimate. -/
theorem sharpPrefix_sub_sharpPrefix {a b : ℝ} (t : ℝ) (hab : a ≤ b) :
    sharpPrefix t b - sharpPrefix t a = PrimeAbel.mangoldtPrefix t a b := by
  unfold sharpPrefix PrimeAbel.mangoldtPrefix coeff
  rw [← Ioc_union_Ioc_eq_Ioc (Nat.zero_le ⌊a⌋₊) (Nat.floor_le_floor hab),
    sum_union (Ioc_disjoint_Ioc_of_le le_rfl)]
  abel

/-- Smoothing both endpoints costs at most two endpoint-ramp errors,
uniformly over dyadic subintervals and frequencies. -/
theorem norm_smooth_sub_mangoldtPrefix {a b δ : ℝ} (t : ℝ)
    (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ 2 * a) (hδ : 0 < δ) (hδ₁ : δ ≤ 1) :
    ‖(smoothPrefix t δ b - smoothPrefix t δ a) - PrimeAbel.mangoldtPrefix t a b‖ ≤
      2 * ((δ + 1 / a) * Real.log (4 * a)) := by
  have ha0 := zero_lt_one.trans_le ha
  have hb0 := ha0.trans_le hab
  have hLog : 0 ≤ Real.log (4 * a) := Real.log_nonneg (by linarith)
  have hxa (x : ℝ) (hx : a ≤ x) (hx₂ : x ≤ 2 * a) :
      (δ + 1 / x) * Real.log (2 * x) ≤ (δ + 1 / a) * Real.log (4 * a) := by
    have hx0 := ha0.trans_le hx
    apply mul_le_mul
    · exact add_le_add_right (one_div_le_one_div_of_le ha0 hx) δ
    · exact Real.log_le_log (by positivity) (by linarith)
    · exact Real.log_nonneg (by linarith)
    · positivity
  rw [← sharpPrefix_sub_sharpPrefix t hab,
    show (smoothPrefix t δ b - smoothPrefix t δ a) - (sharpPrefix t b - sharpPrefix t a) =
      (smoothPrefix t δ b - sharpPrefix t b) - (smoothPrefix t δ a - sharpPrefix t a) by abel]
  refine (norm_sub_le _ _).trans ?_
  have h1 := (norm_smoothPrefix_sub_sharpPrefix t hδ hδ₁ (ha.trans hab)).trans (hxa b hab hb)
  have h2 := (norm_smoothPrefix_sub_sharpPrefix t hδ hδ₁ ha).trans (hxa a le_rfl (by linarith))
  linarith

/-- At ramp width log⁻⁶ a, the uniform transfer error is O(log⁻⁵ a).
This is smaller than the log⁻³ a cancellation needed for the prime band. -/
theorem eventually_smooth_error :
    ∀ᶠ a : ℝ in atTop, ∀ b t : ℝ, a ≤ b → b ≤ 2 * a →
      ‖(smoothPrefix t ((Real.log a ^ 6)⁻¹) b -
        smoothPrefix t ((Real.log a ^ 6)⁻¹) a) - PrimeAbel.mangoldtPrefix t a b‖ ≤
        12 / Real.log a ^ 5 := by
  have hl : ∀ᶠ a : ℝ in atTop, 1 ≤ Real.log a :=
    (tendsto_atTop.1 Real.tendsto_log_atTop) _
  have ho := (isLittleO_log_rpow_rpow_atTop ((6 : ℕ) : ℝ)
    (show 0 < (1 : ℝ) by norm_num)).bound (show (0 : ℝ) < 1 by norm_num)
  filter_upwards [hl, ho, eventually_ge_atTop (2 : ℝ)] with a hL haPow ha
  intro b t hab hb
  have ha1 : 1 ≤ a := by linarith
  have ha0 : 0 < a := by linarith
  have hL0 : 0 < Real.log a := by linarith
  have hpow : Real.log a ^ 6 ≤ a := by
    change ‖Real.log a ^ ((6 : ℕ) : ℝ)‖ ≤ 1 * ‖a ^ (1 : ℝ)‖ at haPow
    simpa only [Real.rpow_natCast, Real.rpow_one, one_mul,
      Real.norm_of_nonneg ha0.le, Real.norm_of_nonneg (pow_nonneg hL0.le _)] using haPow
  have hδ1 : (Real.log a ^ 6)⁻¹ ≤ 1 := by
    simpa using inv_anti₀ (show (0 : ℝ) < 1 by norm_num) (one_le_pow₀ hL (n := 6))
  have hδ : 0 < (Real.log a ^ 6)⁻¹ := by positivity
  have hinv : 1 / a ≤ (Real.log a ^ 6)⁻¹ := by
    rw [one_div]
    exact inv_anti₀ (pow_pos hL0 _) hpow
  have hlog : Real.log (4 * a) ≤ 3 * Real.log a := by
    have h := Real.log_le_log (show 0 < 4 * a by positivity)
      (show 4 * a ≤ a ^ 3 by nlinarith [mul_nonneg (sub_nonneg.mpr ha) (show 0 ≤ a * (a + 2) by positivity)])
    simpa only [Real.log_pow, Nat.cast_ofNat] using h
  refine (norm_smooth_sub_mangoldtPrefix t ha1 hab hb hδ hδ1).trans ?_
  calc
    _ ≤ 2 * (((Real.log a ^ 6)⁻¹ + (Real.log a ^ 6)⁻¹) * (3 * Real.log a)) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul (add_le_add le_rfl hinv) hlog
        (Real.log_nonneg (by linarith)) (by positivity)) (by norm_num)
    _ = _ := by field_simp; norm_num

/-- The positive-real power as an entire function of the exponent. -/
def endpointPower (x : ℝ) (s : ℂ) : ℂ :=
  Complex.exp (s * (Real.log x : ℂ))

theorem endpointPower_eq_cpow {x : ℝ} (hx : 0 < x) (s : ℂ) :
    endpointPower x s = (x : ℂ) ^ s := by
  have hn : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  rw [endpointPower, Complex.cpow_def_of_ne_zero hn, ← Complex.ofReal_log hx.le, mul_comm]

theorem norm_endpointPower {x : ℝ} (hx : 0 < x) (s : ℂ) :
    ‖endpointPower x s‖ = x ^ s.re := by
  rw [endpointPower, Complex.norm_exp, Real.rpow_def_of_pos hx]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
    mul_comm]

/-- The two-endpoint ramp kernel with the singularity at zero filled by
the derivative. Its only possible pole is at -1. -/
def kernel (δ a b : ℝ) (s : ℂ) : ℂ :=
  dslope (fun z => endpointPower b z - endpointPower a z) 0 s *
    (((1 + (δ : ℂ)) * endpointPower (1 + δ) s - 1) / ((δ : ℂ) * (s + 1)))

theorem kernel_eq_of_ne_zero {δ a b : ℝ} {s : ℂ} (hs : s ≠ 0) :
    kernel δ a b s =
      (endpointPower b s - endpointPower a s) *
      ((1 + (δ : ℂ)) * endpointPower (1 + δ) s - 1) /
      ((δ : ℂ) * s * (s + 1)) := by
  rw [kernel, dslope_of_ne _ hs, slope_def_module]
  simp only [sub_zero, endpointPower, zero_mul, Complex.exp_zero, smul_eq_mul,
    div_eq_mul_inv, mul_inv_rev]
  ring

/-- Removing the zero singularity allows a contour shift through zero. -/
theorem kernel_analyticAt {δ a b : ℝ} {s : ℂ} (hδ : δ ≠ 0) (hs : s ≠ -1) :
    AnalyticAt ℂ (kernel δ a b) s := by
  have hp (x : ℝ) : AnalyticAt ℂ (endpointPower x) s := by
    unfold endpointPower
    fun_prop
  have hds := ((hp b).sub (hp a)).dslope 0
  have hD : AnalyticAt ℂ (fun z : ℂ => (δ : ℂ) * (z + 1)) s := by fun_prop
  have hN := ((analyticAt_const (v := (1 + (δ : ℂ)))).mul (hp (1 + δ))).sub
    (analyticAt_const (v := (1 : ℂ)))
  refine hds.mul (hN.div hD (mul_ne_zero ?_ ?_))
  · exact_mod_cast hδ
  · exact fun h => hs (eq_neg_of_add_eq_zero_left h)

/-- On the contour strip used for Perron inversion, the kernel has
quadratic vertical decay away from zero. This bound is uniform in the
dyadic endpoint and the smoothing width. -/
theorem norm_kernel_le {δ a b : ℝ} {s : ℂ}
    (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 2 * a)
    (hs : s ≠ 0) (hRe : s.re ≤ 1) :
    ‖kernel δ a b s‖ ≤ 15 * (a ^ s.re) / (δ * ‖s‖ * ‖s + 1‖) := by
  have hb0 := ha.trans_le hab
  have h1δ : 1 ≤ 1 + δ := by linarith
  have hD : 0 < 1 + δ := by positivity
  have hrb : b ^ s.re ≤ 2 * (a ^ s.re) := by
    have hba : 1 ≤ b / a := (one_le_div ha).2 hab
    have hba₂ : b / a ≤ 2 := (div_le_iff₀ ha).2 hb
    have hr : (b / a) ^ s.re ≤ 2 :=
      (Real.rpow_le_rpow_of_exponent_le hba hRe).trans (by simpa using hba₂)
    rw [show b = (b / a) * a by field_simp, Real.mul_rpow (by positivity) ha.le]
    exact mul_le_mul_of_nonneg_right hr (Real.rpow_nonneg ha.le _)
  have hrδ : (1 + δ) ^ s.re ≤ 2 :=
    (Real.rpow_le_rpow_of_exponent_le h1δ hRe).trans (by rw [Real.rpow_one]; linarith)
  have he1 :
      ‖endpointPower b s - endpointPower a s‖ ≤ 3 * (a ^ s.re) := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_endpointPower hb0, norm_endpointPower ha]
    linarith
  have he2 :
      ‖(1 + (δ : ℂ)) * endpointPower (1 + δ) s - 1‖ ≤ 5 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_endpointPower hD, ← Complex.ofReal_one, ← Complex.ofReal_add,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hD, Complex.ofReal_one, norm_one]
    have h := mul_le_mul (show 1 + δ ≤ 2 by linarith) hrδ
      (Real.rpow_nonneg hD.le _) (show 0 ≤ (2 : ℝ) by norm_num)
    linarith
  rw [kernel_eq_of_ne_zero hs, norm_div, norm_mul, norm_mul, norm_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ]
  apply div_le_div_of_nonneg_right _ (by positivity)
  calc
    _ ≤ (3 * (a ^ s.re)) * 5 := mul_le_mul he1 he2 (norm_nonneg _) (by positivity)
    _ = _ := by ring

/-- A Chebyshev bound on the transition interval controls the endpoint
error without the additional log factor from the pointwise coefficient bound. -/
theorem norm_smoothPrefix_sub_sharpPrefix_le_psi {δ x : ℝ} (t : ℝ)
    (hδ : 0 < δ) (hx : 0 < x) :
    ‖smoothPrefix t δ x - sharpPrefix t x‖ ≤
      (Chebyshev.psi ((1 + δ) * x) - Chebyshev.psi x) / x := by
  rw [smoothPrefix_sub_sharpPrefix t hδ hx]
  let S := Ioc ⌊x⌋₊ ⌊(1 + δ) * x⌋₊
  have hle : x ≤ (1 + δ) * x := by nlinarith [mul_pos hδ hx]
  have hpsi : Chebyshev.psi ((1 + δ) * x) - Chebyshev.psi x =
      ∑ n ∈ S, ArithmeticFunction.vonMangoldt n := by
    unfold Chebyshev.psi
    rw [← Ioc_union_Ioc_eq_Ioc (Nat.zero_le ⌊x⌋₊) (Nat.floor_le_floor hle),
      sum_union (Ioc_disjoint_Ioc_of_le le_rfl)]
    abel
  have hpure (y : ℝ) : ‖PrimeAbel.phase t y‖ = 1 := by
    simp [PrimeAbel.phase, Complex.norm_exp, Complex.mul_re, Complex.mul_im]
  rw [hpsi, Finset.sum_div]
  refine (norm_sum_le _ _).trans (sum_le_sum ?_)
  intro n hn
  have hxn : x < (n : ℝ) := (Nat.floor_lt hx.le).1 (mem_Ioc.mp hn).1
  have hp : ‖PrimeAbel.phase t n‖ = 1 := hpure n
  have hΛ : 0 ≤ ArithmeticFunction.vonMangoldt n := ArithmeticFunction.vonMangoldt_nonneg
  simp only [coeff, norm_mul, norm_div, hp, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (cutoff_nonneg δ x n), abs_of_nonneg hΛ, Complex.norm_natCast]
  calc
    _ ≤ ArithmeticFunction.vonMangoldt n * (1 / (n : ℝ)) * 1 :=
      mul_le_mul_of_nonneg_left (cutoff_le_one δ x n) (by positivity)
    _ = ArithmeticFunction.vonMangoldt n / n := by ring
    _ ≤ _ := div_le_div_of_nonneg_left hΛ hx hxn.le

/-- Given a log-power error in the Chebyshev estimate, a log-cubed ramp
already meets the required log-cubed error tolerance uniformly in frequency. -/
theorem norm_cubed_ramp_error_of_psi {a b C : ℝ} (t : ℝ)
    (ha : 1 < a) (hab : a ≤ b) (hb : b ≤ 2 * a) (hL : 1 ≤ Real.log a) (hC : 0 ≤ C)
    (hψ : ∀ y ∈ Set.Icc a (4 * a),
      |Chebyshev.psi y - y| ≤ C * y / Real.log y ^ 10) :
    ‖(smoothPrefix t ((Real.log a ^ 3)⁻¹) b -
        smoothPrefix t ((Real.log a ^ 3)⁻¹) a) - PrimeAbel.mangoldtPrefix t a b‖ ≤
      (2 + 6 * C) / Real.log a ^ 3 := by
  let L := Real.log a
  let δ := (L ^ 3)⁻¹
  have ha0 : 0 < a := by linarith
  have hL0 : 0 < L := by dsimp [L]; linarith
  have hL' : 1 ≤ L := hL
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδ1 : δ ≤ 1 := by
    simpa [δ] using inv_anti₀ (show (0 : ℝ) < 1 by norm_num) (one_le_pow₀ hL' (n := 3))
  have he (x : ℝ) (hx : a ≤ x) (hx2 : x ≤ 2 * a) :
      ‖smoothPrefix t δ x - sharpPrefix t x‖ ≤ (1 + 3 * C) / L ^ 3 := by
    let y := (1 + δ) * x
    have hx0 := ha0.trans_le hx
    have hxy : x ≤ y := by dsimp [y]; nlinarith [mul_pos hδ hx0]
    have hy2 : y ≤ 2 * x := by
      dsimp [y]
      exact mul_le_mul_of_nonneg_right (by linarith) hx0.le
    have herr (z : ℝ) (hz : z ∈ Set.Icc a (4 * a)) :
        |Chebyshev.psi z - z| ≤ C * z / L ^ 3 := by
      refine (hψ z hz).trans ?_
      have hlog : L ≤ Real.log z := Real.log_le_log ha0 hz.1
      have hpow : L ^ 3 ≤ (Real.log z) ^ 10 := by
        calc
          _ ≤ (Real.log z) ^ 3 := pow_le_pow_left₀ hL0.le hlog 3
          _ ≤ _ := pow_le_pow_right₀ (hL'.trans hlog) (by norm_num)
      exact div_le_div_of_nonneg_left (mul_nonneg hC (ha0.le.trans hz.1)) (pow_pos hL0 _) hpow
    have h1 := le_abs_self (Chebyshev.psi y - y)
    have h2 := neg_le_abs (Chebyshev.psi x - x)
    have hyerr := h1.trans (herr y ⟨hx.trans hxy, by linarith⟩)
    have hxerr := h2.trans (herr x ⟨hx, by linarith⟩)
    have hCy : C * y / L ^ 3 ≤ C * (2 * x) / L ^ 3 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hy2 hC) (by positivity)
    have hψdiff : Chebyshev.psi y - Chebyshev.psi x ≤ (1 + 3 * C) * x / L ^ 3 := by
      have hxy' : y - x = x / L ^ 3 := by dsimp [y, δ]; ring
      linarith [show (1 + 3 * C) * x / L ^ 3 =
        x / L ^ 3 + C * (2 * x) / L ^ 3 + C * x / L ^ 3 by ring]
    refine (norm_smoothPrefix_sub_sharpPrefix_le_psi t hδ hx0).trans ?_
    exact (div_le_div_of_nonneg_right hψdiff hx0.le).trans_eq (by field_simp)
  rw [← sharpPrefix_sub_sharpPrefix t hab,
    show (smoothPrefix t ((Real.log a ^ 3)⁻¹) b - smoothPrefix t ((Real.log a ^ 3)⁻¹) a) -
        (sharpPrefix t b - sharpPrefix t a) =
      (smoothPrefix t δ b - sharpPrefix t b) - (smoothPrefix t δ a - sharpPrefix t a) by
        change (smoothPrefix t δ b - smoothPrefix t δ a) - _ = _
        abel]
  exact (norm_sub_le _ _).trans
    ((add_le_add (he b hab hb) (he a le_rfl (by linarith))).trans_eq (by ring))

end Erdos430Sqrt.PerronRamp

#print axioms Erdos430Sqrt.PerronRamp.cutoff_eq_triangular
#print axioms Erdos430Sqrt.PerronRamp.norm_smoothPrefix_sub_sharpPrefix
#print axioms Erdos430Sqrt.PerronRamp.norm_smooth_sub_mangoldtPrefix
#print axioms Erdos430Sqrt.PerronRamp.eventually_smooth_error
#print axioms Erdos430Sqrt.PerronRamp.kernel_eq_of_ne_zero
#print axioms Erdos430Sqrt.PerronRamp.kernel_analyticAt
#print axioms Erdos430Sqrt.PerronRamp.norm_kernel_le
#print axioms Erdos430Sqrt.PerronRamp.norm_cubed_ramp_error_of_psi
