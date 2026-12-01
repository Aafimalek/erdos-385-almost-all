module

public import PerronDirichlet
public import ZetaDisk

@[expose] public section

noncomputable section

open Complex MeasureTheory Set
open scoped Interval Topology

namespace Erdos430Sqrt.PerronRamp

private theorem norm_upper_tail_le {g : ℝ → ℂ} {C H : ℝ}
    (hH : 0 < H) (hg : Integrable g)
    (h : ∀ u : ℝ, H ≤ u → ‖g u‖ ≤ C / u ^ 2) :
    ‖∫ u in Ici H, g u‖ ≤ C / H := by
  rw [integral_Ici_eq_integral_Ioi]
  have hi := (integrableOn_Ioi_rpow_of_lt (a := (-2 : ℝ)) (by norm_num) hH).const_mul C
  have hle : ∀ u ∈ Ioi H, ‖g u‖ ≤ C * u ^ (-2 : ℝ) := by
    intro u hu
    have hu' := hH.trans (mem_Ioi.mp hu)
    simpa only [Real.rpow_neg hu'.le, Real.rpow_ofNat, div_eq_mul_inv] using
      h u (mem_Ioi.mp hu).le
  calc
    _ ≤ ∫ u in Ioi H, ‖g u‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ u in Ioi H, C * u ^ (-2 : ℝ) :=
      setIntegral_mono_on hg.norm.integrableOn hi measurableSet_Ioi hle
    _ = _ := by
      rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) hH]
      norm_num [Real.rpow_neg_one, div_eq_mul_inv]

/-- Truncating an absolutely integrable vertical line leaves two tails.
A quadratic bound on the integrand gives an explicit error. -/
theorem norm_vertical_truncation_le {f : ℂ → ℂ} {σ H C : ℝ}
    (hH : 0 < H) (hf : Integrable (fun u : ℝ => f (σ + u * I)))
    (h : ∀ u : ℝ, H ≤ |u| → ‖f (σ + u * I)‖ ≤ C / u ^ 2) :
    ‖VerticalIntegral f σ - VIntegral f σ (-H) H‖ ≤ 2 * C / H := by
  let g : ℝ → ℂ := fun u => f (σ + u * I)
  have hu : ‖∫ u in Ici H, g u‖ ≤ C / H :=
    norm_upper_tail_le hH hf (fun u hu => h u (hu.trans (le_abs_self u)))
  have hneg : Integrable (fun u : ℝ => g (-u)) :=
    (Measure.measurePreserving_neg (volume : Measure ℝ)).integrable_comp_of_integrable hf
  have hl : ‖∫ u in Iic (-H), g u‖ ≤ C / H := by
    rw [← integral_comp_neg_Ioi H g, ← integral_Ici_eq_integral_Ioi]
    refine norm_upper_tail_le hH hneg (fun u hu => ?_)
    simpa only [even_two.neg_pow] using h (-u) (by rw [abs_neg]; exact hu.trans (le_abs_self u))
  rw [verticalIntegral_split_three (-H) H hf]
  have he : (I • (∫ u in Iic (-H), g u) + VIntegral f σ (-H) H +
      I • (∫ u in Ici H, g u)) - VIntegral f σ (-H) H =
      I • (∫ u in Iic (-H), g u) + I • (∫ u in Ici H, g u) := by abel
  rw [he]
  calc
    _ ≤ ‖I • (∫ u in Iic (-H), g u)‖ + ‖I • (∫ u in Ici H, g u)‖ := norm_add_le _ _
    _ ≤ C / H + C / H := by simpa only [norm_smul, norm_I, one_mul] using add_le_add hl hu
    _ = _ := by ring

/-- The two-endpoint kernel times the zeta logarithmic derivative. -/
def integrand (t δ a b : ℝ) (s : ℂ) : ℂ :=
  kernel δ a b s * (-deriv riemannZeta (zetaAnchor t + s) / riemannZeta (zetaAnchor t + s))

/-- Uniform right-line estimates give explicit truncation errors for
the normalized smoothed-prefix identity. -/
theorem norm_truncation_error {δ a b σ H M : ℝ} (t : ℝ)
    (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 2 * a)
    (hσ : 0 < σ) (hσ₁ : σ ≤ 1) (hH : 0 < H) (hM : 0 ≤ M)
    (h : ∀ u : ℝ, ‖-deriv riemannZeta (zetaAnchor t + (σ + u * I)) /
      riemannZeta (zetaAnchor t + (σ + u * I))‖ ≤ M) :
    ‖(smoothPrefix t δ b - smoothPrefix t δ a) -
      VIntegral' (integrand t δ a b) σ (-H) H‖ ≤ 30 * a ^ σ * M / (δ * H) := by
  let g := integrand t δ a b
  have hpos (u : ℝ) : 1 < (zetaAnchor t + (σ + u * I)).re := by
    simpa [zetaAnchor] using hσ
  have hct : Continuous (fun u : ℝ => -deriv riemannZeta (zetaAnchor t + (σ + u * I)) /
      riemannZeta (zetaAnchor t + (σ + u * I))) := by
    apply continuous_iff_continuousAt.2
    intro u
    have hz : zetaAnchor t + (σ + u * I) ≠ 1 := by
      intro he
      have := hpos u
      rw [he, one_re] at this
      exact (lt_irrefl _ this)
    have hz₀ := riemannZeta_ne_zero_of_one_lt_re (hpos u)
    have han := analyticAt_riemannZeta hz
    have hc : ContinuousAt (fun u : ℝ => zetaAnchor t + ((σ : ℂ) + u * I)) u := by
      fun_prop
    have hq : ContinuousAt (fun z => -deriv riemannZeta z / riemannZeta z)
        (zetaAnchor t + (σ + u * I)) := ((han.deriv.neg).div han hz₀).continuousAt
    exact ContinuousAt.comp (f := fun v : ℝ => zetaAnchor t + ((σ : ℂ) + v * I))
      (g := fun z : ℂ => -deriv riemannZeta z / riemannZeta z) hq hc
  have hi := integrable_kernel_line hδ ha (ha.trans_le hab) hσ
  have hI : Integrable (fun u : ℝ => g (σ + u * I)) := by
    apply Integrable.mono' (hi.norm.mul_const M)
    · exact hi.aestronglyMeasurable.mul hct.aestronglyMeasurable
    · apply ae_of_all
      intro u
      change ‖integrand t δ a b (σ + u * I)‖ ≤ _
      rw [integrand, norm_mul]
      exact mul_le_mul_of_nonneg_left (h u) (norm_nonneg _)
  let C : ℝ := 15 * a ^ σ * M / δ
  have hpoint (u : ℝ) (hu : H ≤ |u|) : ‖g (σ + u * I)‖ ≤ C / u ^ 2 := by
    let s : ℂ := σ + u * I
    have hre : s.re = σ := by simp [s]
    have hs : s ≠ 0 := by
      intro he
      have hh := congrArg Complex.re he
      rw [hre, zero_re] at hh
      exact hσ.ne' hh
    have h₁ : |u| ≤ ‖s‖ := by simpa [s] using Complex.abs_im_le_norm s
    have h₂ : |u| ≤ ‖s + 1‖ := by simpa [s] using Complex.abs_im_le_norm (s + 1)
    have hD : δ * |u| * |u| ≤ δ * ‖s‖ * ‖s + 1‖ := by
      gcongr
    have hD₀ : 0 < δ * |u| * |u| := by positivity [hH.trans_le hu]
    have hN : 0 ≤ 15 * a ^ σ := by positivity
    have hk := norm_kernel_le hδ hδ₁ ha hab hb hs (hre ▸ hσ₁)
    rw [hre] at hk
    change ‖integrand t δ a b s‖ ≤ _
    rw [integrand, norm_mul]
    calc
      _ ≤ (15 * a ^ σ / (δ * ‖s‖ * ‖s + 1‖)) * M :=
        mul_le_mul hk (h u) (norm_nonneg _) (by positivity)
      _ ≤ (15 * a ^ σ / (δ * |u| * |u|)) * M :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hN hD₀ hD) hM
      _ = _ := by
        rw [show δ * |u| * |u| = δ * u ^ 2 by rw [mul_assoc, ← sq_abs]; ring]
        unfold C
        ring
  have htail := norm_vertical_truncation_le hH hI hpoint
  rw [← vertical_kernel_zeta t hδ ha hab hσ]
  have hnorm : ‖(1 / (2 * (Real.pi : ℂ) * I) : ℂ)‖ ≤ 1 := by
    rw [norm_div, norm_one, norm_mul, norm_I, mul_one, norm_mul, Complex.norm_ofNat,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    exact (div_le_one (by positivity)).2 (by linarith [Real.pi_gt_three])
  change ‖(1 / (2 * (Real.pi : ℂ) * I) : ℂ) • VerticalIntegral g σ -
    (1 / (2 * (Real.pi : ℂ) * I) : ℂ) • VIntegral g σ (-H) H‖ ≤ _
  rw [← smul_sub, norm_smul]
  calc
    _ ≤ ‖VerticalIntegral g σ - VIntegral g σ (-H) H‖ :=
      mul_le_of_le_one_left (norm_nonneg _) hnorm
    _ ≤ _ := htail
    _ = _ := by unfold C; ring


/-- With `σ = 1/log a` and the wider ramp, cutting the contour at height
at least `(log a)^7` costs at most a constant times `(log a)^(-3)`. -/
theorem eventually_norm_truncation_error (t : ℝ) :
    ∀ᶠ a : ℝ in Filter.atTop, ∀ b H : ℝ, a ≤ b → b ≤ 2 * a → Real.log a ^ 7 ≤ H →
      ‖(smoothPrefix t ((Real.log a) ^ 3)⁻¹ b -
        smoothPrefix t ((Real.log a) ^ 3)⁻¹ a) -
        VIntegral' (integrand t ((Real.log a) ^ 3)⁻¹ a b) (Real.log a)⁻¹ (-H) H‖
        ≤ 60 * Real.exp 1 / Real.log a ^ 3 := by
  obtain ⟨C, ε, hC, hε, hright⟩ := norm_zeta_logDeriv_right_line
  have hL : ∀ᶠ a : ℝ in Filter.atTop, max 1 (max C (2 / ε)) ≤ Real.log a :=
    Real.tendsto_log_atTop.eventually (Filter.eventually_ge_atTop _)
  filter_upwards [hL, Filter.eventually_ge_atTop (1 : ℝ)] with a hL ha b H hab hb hH
  let L := Real.log a
  have hL1 : 1 ≤ L := (le_max_left _ _).trans hL
  have hLC : C ≤ L := ((le_max_left C (2 / ε)).trans (le_max_right 1 _)).trans hL
  have hLε : 2 / ε ≤ L := ((le_max_right C _).trans (le_max_right 1 _)).trans hL
  have hL0 : 0 < L := zero_lt_one.trans_le hL1
  have hLinv : L⁻¹ < ε := by
    have he := (div_le_iff₀ hε).1 hLε
    apply (inv_lt_comm₀ hL0 hε).2
    rw [← one_div]
    exact (div_lt_iff₀ hε).2 (by linarith)
  have hL3 : 1 ≤ L ^ 3 := by exact one_le_pow₀ hL1
  have hHu : 0 < H := (pow_pos hL0 7).trans_le hH
  have hright' (u : ℝ) : ‖-deriv riemannZeta (zetaAnchor t + ((L⁻¹ : ℝ) + u * I)) /
        riemannZeta (zetaAnchor t + ((L⁻¹ : ℝ) + u * I))‖ ≤ L + C := by
    have hh := hright L⁻¹ (inv_pos.mpr hL0) hLinv (t + u)
    simp only [Complex.ofReal_add, one_div, inv_inv] at hh
    have he : zetaAnchor t + ((↑L⁻¹ : ℂ) + (u : ℂ) * I) =
        1 + (↑L⁻¹ : ℂ) + ((↑t : ℂ) + ↑u) * I := by
      unfold zetaAnchor
      ring
    rw [he]
    exact hh
  have hbound := norm_truncation_error t (inv_pos.mpr (pow_pos hL0 3))
    (inv_le_one_of_one_le₀ hL3) (zero_lt_one.trans_le ha) hab hb (inv_pos.mpr hL0)
    (inv_le_one_of_one_le₀ hL1) hHu (add_nonneg hL0.le hC) hright'
  change _ ≤ 60 * Real.exp 1 / L ^ 3
  refine hbound.trans ?_
  have hPow : a ^ L⁻¹ = Real.exp 1 := by
    rw [Real.rpow_def_of_pos (zero_lt_one.trans_le ha)]
    change Real.exp (L * L⁻¹) = _
    rw [mul_inv_cancel₀ hL0.ne']
  rw [hPow]
  calc
    _ ≤ 30 * Real.exp 1 * (2 * L) / ((L ^ 3)⁻¹ * L ^ 7) := by
      refine (div_le_div_of_nonneg_right ?_ (by positivity : 0 ≤ (L ^ 3)⁻¹ * H)).trans
        (div_le_div_of_nonneg_left (by positivity) (by positivity) ?_)
      · gcongr
        linarith
      · gcongr
    _ = _ := by field_simp [hL0.ne']; ring

end Erdos430Sqrt.PerronRamp

/-- info: 'Erdos430Sqrt.PerronRamp.norm_truncation_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Erdos430Sqrt.PerronRamp.norm_truncation_error
/-- info: 'Erdos430Sqrt.PerronRamp.eventually_norm_truncation_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Erdos430Sqrt.PerronRamp.eventually_norm_truncation_error
