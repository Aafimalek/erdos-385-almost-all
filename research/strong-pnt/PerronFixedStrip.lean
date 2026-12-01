module

public import PerronRectangle
public import ThetaFromStrongPsi
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

noncomputable section

open Complex Filter Set Asymptotics
open scoped Topology

namespace Erdos430Sqrt.PerronRamp

/-- The only analytic hypothesis left in the fixed-strip route. It is
required at sufficiently large heights, not at all heights. -/
def FixedStripNonvanishing : Prop :=
  ∃ T : ℝ, ∀ z : ℂ, T ≤ |z.im| → 63 / 64 ≤ z.re → riemannZeta z ≠ 0

private theorem log_pow_le_rpow_eventually (k : ℕ) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ a : ℝ in atTop, Real.log a ^ k ≤ a ^ r := by
  have hh := (isLittleO_log_rpow_rpow_atTop (k : ℝ) hr).bound one_pos
  filter_upwards [hh, eventually_ge_atTop (1 : ℝ)] with a hh ha
  change ‖Real.log a ^ (k : ℝ)‖ ≤ 1 * ‖a ^ r‖ at hh
  have ha0 : 0 ≤ a := by linarith
  simpa only [Real.rpow_natCast, one_mul, Real.norm_of_nonneg
    (pow_nonneg (Real.log_nonneg ha) k), Real.norm_of_nonneg (Real.rpow_nonneg ha0 r)]
    using hh

private theorem ratio_le_logcube {A D L H : ℝ} (hL : 0 < L) (hH : 0 < H)
    (h : A * L ^ 6 ≤ D * H) :
    A / ((L ^ 3)⁻¹ * H) ≤ D / L ^ 3 := by
  calc
    _ = (A * L ^ 6 / H) / L ^ 3 := by
      field_simp [hL.ne', hH.ne']
    _ ≤ _ := div_le_div_of_nonneg_right ((div_le_iff₀ hH).2 h) (by positivity)

/-- A fixed zero-free half-plane gives the required cancellation for the
smoothed sum, uniformly on the dyadic upper band. -/
theorem smoothed_upper_band_of_fixed_strip (hZ : FixedStripNonvanishing) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ a : ℝ in atTop, ∀ b t : ℝ, a ≤ b → b ≤ 2 * a →
      Real.log a ^ 7 < |t| → |t| ≤ a ^ 2 →
      ‖smoothPrefix t ((Real.log a ^ 3)⁻¹) b -
        smoothPrefix t ((Real.log a ^ 3)⁻¹) a‖ ≤ K / Real.log a ^ 3 := by
  obtain ⟨T, hZ⟩ := hZ
  obtain ⟨C, ε, hC, hε, hR⟩ := exists_smoothed_mangoldt_bound_of_zero_free_box
  let D : ℝ := 144 * 128 * (Real.log 10 + 2 + Real.log 129)
  have hD : 0 ≤ D := by
    unfold D
    positivity [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 10),
      Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 129)]
  let K : ℝ := 120 * Real.exp 1 + 7680 * Real.pi * D + 120 * Real.exp 1 * D
  refine ⟨K, by unfold K; positivity, ?_⟩
  have hlog : ∀ᶠ a : ℝ in atTop, max 64 (max (2 / ε) (max C (2 * |T| + 8))) ≤ Real.log a :=
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [hlog, eventually_ge_atTop (2 : ℝ),
    log_pow_le_rpow_eventually 7 (show (0 : ℝ) < 1 / 128 by norm_num)]
      with a hlog ha hsmall b t hab hb hlo hhi
  let L := Real.log a
  let H := |t| / 2
  let M := 144 * (Real.log (7 + 2 * (|t| + H)) + Real.log (1 + 1 / (1 / 128 : ℝ))) / (1 / 128)
  have hLa : 64 ≤ L := (le_max_left _ _).trans hlog
  have hLb := (le_max_right (64 : ℝ) _).trans hlog
  have hLε : 2 / ε ≤ L := (le_max_left _ _).trans hLb
  have hLc : C ≤ L := (le_max_left _ _).trans ((le_max_right _ _).trans hLb)
  have hLt : 2 * |T| + 8 ≤ L := (le_max_right _ _).trans ((le_max_right _ _).trans hLb)
  have hL1 : 1 ≤ L := by linarith
  have hL0 : 0 < L := by linarith
  have hL7 : L ^ 7 ≤ 2 * H := by dsimp [L, H] at *; linarith
  have hLL7 : L ≤ L ^ 7 := by
    simpa only [pow_one] using (pow_le_pow_right₀ hL1 (show 1 ≤ (7 : ℕ) by decide))
  have hH : 0 < H := by linarith
  have hH1 : 1 ≤ H := by linarith
  have hHt : H + 2 ≤ |t| := by dsimp [H] at *; linarith
  have hInv : L⁻¹ < ε := by
    apply (inv_lt_comm₀ hL0 hε).2
    rw [← one_div]
    exact (div_lt_iff₀ hε).2 (by linarith [(div_le_iff₀ hε).1 hLε])
  have hInv₃ : L⁻¹ ≤ 3 * (1 / 128 : ℝ) :=
    (inv_anti₀ (by norm_num : 0 < (64 : ℝ)) hLa).trans (by norm_num)
  have hbox (z : ℂ) (hz : 1 - 2 * (1 / 128 : ℝ) ≤ z.re)
      (hzi : |z.im - t| ≤ H + 3 * (1 / 128 : ℝ)) : riemannZeta z ≠ 0 := by
    apply hZ
    · have hh := abs_add_le z.im (-(z.im - t))
      rw [show z.im + -(z.im - t) = t by ring, abs_neg] at hh
      have hT' := le_abs_self T
      dsimp [H] at *
      linarith
    · linarith
  have hbound := hR t (L ^ 3)⁻¹ a b L⁻¹ H (1 / 128) (by positivity)
    (inv_le_one_of_one_le₀ (one_le_pow₀ hL1)) (by linarith) hab hb (by positivity)
    (inv_le_one_of_one_le₀ hL1) hInv hInv₃ (by norm_num) (by norm_num) hH hHt hbox
  have hE : a ^ L⁻¹ = Real.exp 1 := by
    rw [Real.rpow_def_of_pos (show 0 < a by linarith)]
    change Real.exp (L * L⁻¹) = _
    rw [mul_inv_cancel₀ hL0.ne']
  have hM : M ≤ D * L := by
    have hA : 7 + 2 * (|t| + H) ≤ 10 * a ^ 2 := by
      dsimp [H]; nlinarith
    have hlog₁ := Real.log_le_log (by positivity : 0 < 7 + 2 * (|t| + H)) hA
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at hlog₁
    change Real.log (7 + 2 * (|t| + H)) ≤ Real.log 10 + 2 * L at hlog₁
    have hC' : 0 ≤ Real.log 10 + Real.log 129 := by
      exact add_nonneg (Real.log_nonneg (by norm_num)) (Real.log_nonneg (by norm_num))
    have hP := mul_le_mul_of_nonneg_left hL1 hC'
    unfold M D
    norm_num
    nlinarith only [hlog₁, hP]
  have hleftDecay : a ^ (-(1 / 128 : ℝ)) * L ^ 7 ≤ 1 := by
    rw [Real.rpow_neg (by positivity)]
    exact (inv_mul_le_one₀ (by positivity)).2 hsmall
  have hW : L⁻¹ + 1 / 128 ≤ 2 := by
    have := inv_le_one_of_one_le₀ hL1
    linarith
  have h₁ : 30 * Real.exp 1 * (1 / L⁻¹ + C) / ((L ^ 3)⁻¹ * H) ≤
      (120 * Real.exp 1) / L ^ 3 := by
    rw [one_div, inv_inv]
    apply ratio_le_logcube hL0 hH
    have hc := mul_le_mul_of_nonneg_right (show L + C ≤ 2 * L by linarith)
      (show 0 ≤ 30 * Real.exp 1 * L ^ 6 by positivity)
    have hh := mul_le_mul_of_nonneg_left hL7 (show 0 ≤ 60 * Real.exp 1 by positivity)
    nlinarith only [hc, hh]
  have h₂ : 60 * Real.pi * a ^ (-(1 / 128 : ℝ)) * M / ((L ^ 3)⁻¹ * (1 / 128)) ≤
      (7680 * Real.pi * D) / L ^ 3 := by
    apply ratio_le_logcube hL0 (by norm_num)
    have hc := mul_le_mul_of_nonneg_right hM
      (show 0 ≤ 60 * Real.pi * a ^ (-(1 / 128 : ℝ)) * L ^ 6 by positivity)
    have hh := mul_le_mul_of_nonneg_left hleftDecay
      (show 0 ≤ 60 * Real.pi * D by positivity)
    nlinarith only [hc, hh]
  have h₃ : 30 * Real.exp 1 * M * (L⁻¹ + 1 / 128) / ((L ^ 3)⁻¹ * H ^ 2) ≤
      (120 * Real.exp 1 * D) / L ^ 3 := by
    apply ratio_le_logcube hL0 (by positivity)
    have hMW := mul_le_mul hM hW (by positivity : 0 ≤ L⁻¹ + 1 / 128) (show 0 ≤ D * L by positivity)
    have hc := mul_le_mul_of_nonneg_right hMW
      (show 0 ≤ 30 * Real.exp 1 * L ^ 6 by positivity)
    have hh : L ^ 7 ≤ 2 * H ^ 2 := hL7.trans (by nlinarith [mul_nonneg hH.le (sub_nonneg.mpr hH1)])
    have hh' := mul_le_mul_of_nonneg_left hh (show 0 ≤ 60 * Real.exp 1 * D by positivity)
    nlinarith only [hc, hh']
  change ‖_‖ ≤ _ at hbound
  rw [hE] at hbound
  exact hbound.trans ((add_le_add h₁ (add_le_add h₂ h₃)).trans_eq (by unfold K; ring))

private theorem psi_log_pow_eventually (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ a : ℝ in atTop,
      |Chebyshev.psi a - a| ≤ C * a / Real.log a ^ k := by
  obtain ⟨c, hc, hp⟩ := StrongPNT
  obtain ⟨Cp, hCp⟩ := isBigO_iff.mp hp
  have hexp : ∀ᶠ x : ℝ in atTop,
      Real.log x ^ k * Real.exp (-c * √(Real.log x)) ≤ 1 := by
    have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero
      (2 * (k : ℝ)) c hc).comp (Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop)
    filter_upwards [ht.eventually_lt_const (show (0 : ℝ) < 1 by norm_num),
      eventually_ge_atTop (1 : ℝ)] with x hx hx1
    have hl0 := Real.log_nonneg hx1
    have hpow : (√(Real.log x)) ^ (2 * (k : ℝ)) = Real.log x ^ k := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hl0]
      rw [show (1 / 2 : ℝ) * (2 * (k : ℝ)) = k by ring, Real.rpow_natCast]
    change (√(Real.log x)) ^ (2 * (k : ℝ)) * Real.exp (-c * √(Real.log x)) < 1 at hx
    rw [hpow] at hx
    exact hx.le
  refine ⟨|Cp|, abs_nonneg _, ?_⟩
  filter_upwards [hCp, hexp, eventually_ge_atTop (2 : ℝ)] with x hx hE hx2
  have hx0 : 0 < x := by linarith
  have hl0 : 0 < Real.log x := Real.log_pos (by linarith)
  have hk0 : 0 < Real.log x ^ k := by positivity
  have hpsi : |Chebyshev.psi x - x| ≤
      |Cp| * (x * Real.exp (-c * √(Real.log x))) := by
    change ‖Chebyshev.psi x - x‖ ≤ Cp * ‖x * Real.exp
      (-c * Real.log x ^ ((1 : ℝ) / 2))‖ at hx
    have hprod : 0 < x * Real.exp (-c * √(Real.log x)) := by positivity
    simp only [← Real.sqrt_eq_rpow, Real.norm_eq_abs, abs_of_pos hprod] at hx
    exact hx.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
  apply (le_div_iff₀ hk0).2
  calc
    _ ≤ (|Cp| * (x * Real.exp (-c * √(Real.log x)))) * Real.log x ^ k :=
      mul_le_mul_of_nonneg_right hpsi hk0.le
    _ = (|Cp| * x) * (Real.log x ^ k * Real.exp (-c * √(Real.log x))) := by ring
    _ ≤ _ := by simpa using mul_le_mul_of_nonneg_left hE (by positivity : 0 ≤ |Cp| * x)

/-- The unsmoothed normalized von Mangoldt bound on the dyadic upper band. -/
theorem mangoldt_dyadic_of_fixed_strip (hZ : FixedStripNonvanishing) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ a : ℝ in atTop, ∀ b t : ℝ, a ≤ b → b ≤ 2 * a →
      Real.log a ^ 7 < |t| → |t| ≤ a ^ 2 →
      ‖PrimeAbel.mangoldtPrefix t a b‖ ≤ K / Real.log a ^ 3 := by
  obtain ⟨K, hK, hS⟩ := smoothed_upper_band_of_fixed_strip hZ
  obtain ⟨C, hC, hψ⟩ := psi_log_pow_eventually 10
  obtain ⟨A, hA⟩ := eventually_atTop.1 hψ
  refine ⟨K + (2 + 6 * C), by positivity, ?_⟩
  filter_upwards [hS, eventually_ge_atTop A, eventually_ge_atTop (2 : ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1 : ℝ))]
    with a hS ha ha2 hL b t hab hb hlt hle
  have hB := norm_cubed_ramp_error_of_psi t (by linarith) hab hb hL hC
    (fun x hx => hA x (ha.trans hx.1))
  let S := smoothPrefix t ((Real.log a ^ 3)⁻¹) b -
          smoothPrefix t ((Real.log a ^ 3)⁻¹) a
  calc
    ‖PrimeAbel.mangoldtPrefix t a b‖ = ‖S - (S - PrimeAbel.mangoldtPrefix t a b)‖ := by
      rw [sub_sub_cancel]
    _ ≤ ‖S‖ + ‖S - PrimeAbel.mangoldtPrefix t a b‖ := norm_sub_le _ _
    _ ≤ _ := by
      rw [add_div]
      exact add_le_add (hS b t hab hb hlt hle) hB

end Erdos430Sqrt.PerronRamp

/-- info: 'Erdos430Sqrt.PerronRamp.smoothed_upper_band_of_fixed_strip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Erdos430Sqrt.PerronRamp.smoothed_upper_band_of_fixed_strip
/-- info: 'Erdos430Sqrt.PerronRamp.mangoldt_dyadic_of_fixed_strip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Erdos430Sqrt.PerronRamp.mangoldt_dyadic_of_fixed_strip
