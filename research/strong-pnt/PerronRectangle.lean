module

public import PerronTails

@[expose] public section

noncomputable section

open Complex MeasureTheory Set
open scoped Interval

namespace Erdos430Sqrt.PerronRamp

/-- If the shifted rectangle contains no pole or zeta zero, its
right vertical integral is the sum of the other three sides. -/
theorem vertical_shift_on_rectangle {δ a b σ H η : ℝ} (t : ℝ)
    (hδ : δ ≠ 0) (hη : η < 1) (hσ : 0 ≤ σ + η)
    (hH : 0 ≤ H) (ht : H < |t|)
    (hz : ∀ s ∈ (Icc (-η) σ ×ℂ Icc (-H) H), riemannZeta (zetaAnchor t + s) ≠ 0) :
    VIntegral (integrand t δ a b) σ (-H) H =
      VIntegral (integrand t δ a b) (-η) (-H) H +
        HIntegral (integrand t δ a b) (-η) σ H -
        HIntegral (integrand t δ a b) (-η) σ (-H) := by
  let f := integrand t δ a b
  let z : ℂ := ⟨-η, -H⟩
  let w : ℂ := ⟨σ, H⟩
  have hrect : Rectangle z w = (Icc (-η) σ ×ℂ Icc (-H) H) := by
    unfold Rectangle
    rw [show z.re = -η from rfl, show w.re = σ from rfl,
      show z.im = -H from rfl, show w.im = H from rfl,
      uIcc_of_le (show -η ≤ σ by linarith),
      uIcc_of_le (show -H ≤ H by linarith)]
  have hf : HolomorphicOn f (Rectangle z w) := by
    intro s hs
    rw [hrect, Complex.mem_reProdIm] at hs
    have hne₁ : s ≠ -1 := by
      intro he
      have hh := hs.1.1
      rw [he, neg_re, one_re] at hh
      linarith
    have hne₂ : zetaAnchor t + s ≠ 1 := by
      intro he
      have hi := congrArg Complex.im he
      have hs' : t + s.im = 0 := by simpa [zetaAnchor] using hi
      have ha : |s.im| ≤ H := abs_le.2 hs.2
      rw [show s.im = -t by linarith, abs_neg] at ha
      exact (not_le_of_gt ht) ha
    have hζ := analyticAt_riemannZeta hne₂
    have hζ₀ := hz s (by rw [Complex.mem_reProdIm]; exact hs)
    have hL := (hζ.deriv.neg).div hζ hζ₀
    have hc : AnalyticAt ℂ (fun v : ℂ => zetaAnchor t + v) s := by fun_prop
    exact ((kernel_analyticAt hδ hne₁).mul (hL.fun_comp hc)).differentiableAt.differentiableWithinAt
  have hp := hf.vanishesOnRectangle subset_rfl
  change HIntegral f (-η) σ (-H) - HIntegral f (-η) σ H +
    VIntegral f σ (-H) H - VIntegral f (-η) (-H) H = 0 at hp
  change _ = _
  linear_combination hp

private theorem norm_horizontal_edge {δ a b σ H η M u : ℝ} (t : ℝ)
    (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ 2 * a)
    (hσ : σ ≤ 1) (hησ : -η ≤ σ) (hH : 0 < H) (hu : |u| = H) (hM : 0 ≤ M)
    (h : ∀ x ∈ Icc (-η) σ, ‖-deriv riemannZeta (zetaAnchor t + (x + u * I)) /
      riemannZeta (zetaAnchor t + (x + u * I))‖ ≤ M) :
    ‖HIntegral (integrand t δ a b) (-η) σ u‖ ≤
      15 * a ^ σ * M * (σ + η) / (δ * H ^ 2) := by
  unfold HIntegral
  have hp (x : ℝ) (hx : x ∈ Ioc (-η) σ) :
      ‖integrand t δ a b (x + u * I)‖ ≤ 15 * a ^ σ * M / (δ * H ^ 2) := by
    let s : ℂ := x + u * I
    have h₁ : H ≤ ‖s‖ := by simpa [s, hu] using Complex.abs_im_le_norm s
    have h₂ : H ≤ ‖s + 1‖ := by simpa [s, hu] using Complex.abs_im_le_norm (s + 1)
    have hs : s ≠ 0 := norm_pos_iff.mp (hH.trans_le h₁)
    have hRe : s.re = x := by simp [s]
    have hK := norm_kernel_le hδ hδ₁ (zero_lt_one.trans_le ha) hab hb hs
      (hRe ▸ hx.2.trans hσ)
    rw [hRe] at hK
    have hD : δ * H ^ 2 ≤ δ * ‖s‖ * ‖s + 1‖ := by
      rw [pow_two, ← mul_assoc]
      gcongr
    have ha' : a ^ x ≤ a ^ σ := Real.rpow_le_rpow_of_exponent_le ha hx.2
    change ‖integrand t δ a b s‖ ≤ _
    rw [integrand, norm_mul]
    calc
      _ ≤ (15 * a ^ x / (δ * ‖s‖ * ‖s + 1‖)) * M :=
        mul_le_mul hK (h x ⟨hx.1.le, hx.2⟩) (norm_nonneg _) (by positivity)
      _ ≤ (15 * a ^ σ / (δ * H ^ 2)) * M := by
        apply mul_le_mul_of_nonneg_right _ hM
        exact (div_le_div_of_nonneg_right (by gcongr) (by positivity)).trans
          (div_le_div_of_nonneg_left (by positivity) (by positivity) hD)
      _ = _ := by ring
  have hbound := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := -η) (b := σ) (fun x hx => hp x (by simpa only [uIoc_of_le hησ] using hx))
  simp only [sub_neg_eq_add, abs_of_nonneg (by linarith : 0 ≤ σ + η)] at hbound
  exact hbound.trans_eq (by ring)

private theorem norm_left_edge {δ a b H η M : ℝ} (t : ℝ)
    (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 2 * a)
    (hη : 0 < η) (hη' : η ≤ 1 / 2) (hH : 0 < H) (hM : 0 ≤ M)
    (h : ∀ u ∈ Icc (-H) H, ‖-deriv riemannZeta (zetaAnchor t + (-η + u * I)) /
      riemannZeta (zetaAnchor t + (-η + u * I))‖ ≤ M) :
    ‖VIntegral (integrand t δ a b) (-η) (-H) H‖ ≤
      60 * Real.pi * a ^ (-η) * M / (δ * η) := by
  let K := 60 * a ^ (-η) * M / (δ * η)
  have hK₀ : 0 ≤ K := by dsimp [K]; positivity
  have hp (u : ℝ) (hu : u ∈ Ioc (-H) H) :
      ‖integrand t δ a b (-η + u * I)‖ ≤ K * (1 + u ^ 2)⁻¹ := by
    let s : ℂ := -η + u * I
    have hsre : s.re = -η := by simp [s]
    have hs₁ : η ≤ ‖s‖ := by
      have hh := Complex.abs_re_le_norm s
      rwa [hsre, abs_neg, abs_of_pos hη] at hh
    have hs₂ : 1 / 2 ≤ ‖s + 1‖ := by
      have hh := Complex.abs_re_le_norm (s + 1)
      rw [add_re, hsre, one_re, abs_of_nonneg (by linarith)] at hh
      linarith
    have hu₁ : |u| ≤ ‖s‖ := by simpa [s] using Complex.abs_im_le_norm s
    have hu₂ : |u| ≤ ‖s + 1‖ := by simpa [s] using Complex.abs_im_le_norm (s + 1)
    have hD : η * (1 + u ^ 2) ≤ 4 * (‖s‖ * ‖s + 1‖) := by
      by_cases hu' : u ^ 2 ≤ 1
      · have hA := mul_le_mul hs₁ hs₂ (by norm_num : 0 ≤ (1 : ℝ) / 2) (norm_nonneg s)
        nlinarith
      · have hA := mul_le_mul hu₁ hu₂ (abs_nonneg u) (norm_nonneg s)
        rw [← pow_two, sq_abs] at hA
        nlinarith [mul_nonneg (sub_nonneg.mpr hη') (sq_nonneg u)]
    have hD' : δ * η * (1 + u ^ 2) / 4 ≤ δ * ‖s‖ * ‖s + 1‖ := by
      have hh := mul_le_mul_of_nonneg_left hD hδ.le
      linarith only [show δ * (η * (1 + u ^ 2)) = δ * η * (1 + u ^ 2) by ring,
        show δ * (4 * (‖s‖ * ‖s + 1‖)) = 4 * (δ * ‖s‖ * ‖s + 1‖) by ring, hh]
    have hk := norm_kernel_le hδ hδ₁ ha hab hb (norm_pos_iff.mp (hη.trans_le hs₁))
      (hsre ▸ (show -η ≤ 1 by linarith))
    rw [hsre] at hk
    change ‖integrand t δ a b s‖ ≤ _
    rw [integrand, norm_mul]
    calc
      _ ≤ (15 * a ^ (-η) / (δ * ‖s‖ * ‖s + 1‖)) * M :=
        mul_le_mul hk (h u ⟨hu.1.le, hu.2⟩) (norm_nonneg _) (by positivity)
      _ ≤ (15 * a ^ (-η) / (δ * η * (1 + u ^ 2) / 4)) * M :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by positivity)
          (by positivity) hD') hM
      _ = _ := by
        have hsq : (1 + u ^ 2 : ℝ) ≠ 0 := by positivity
        unfold K
        field_simp [hδ.ne', hη.ne', hsq]
        ring
  have hi : Continuous (fun u : ℝ => K * (1 + u ^ 2)⁻¹) := by
    have hq : Continuous (fun u : ℝ => 1 + u ^ 2) := by fun_prop
    exact continuous_const.mul (hq.inv₀ (fun u => by positivity))
  unfold VIntegral
  rw [norm_smul, norm_I, one_mul]
  simp only [Complex.ofReal_neg]
  calc
    _ ≤ ∫ u in -H..H, K * (1 + u ^ 2)⁻¹ :=
      intervalIntegral.norm_integral_le_of_norm_le (by linarith)
        (Filter.Eventually.of_forall hp) (hi.intervalIntegrable _ _)
    _ ≤ 60 * Real.pi * a ^ (-η) * M / (δ * η) := by
      rw [intervalIntegral.integral_const_mul, integral_inv_one_add_sq]
      have hp' : Real.arctan H - Real.arctan (-H) ≤ Real.pi :=
        by linarith [Real.arctan_lt_pi_div_two H, Real.neg_pi_div_two_lt_arctan (-H)]
      exact (mul_le_mul_of_nonneg_left hp' hK₀).trans_eq (by unfold K; ring)

/-- Shift the finite contour through a rectangle on which zeta has no zeros.
The right segment is controlled by the left segment and both horizontal edges. -/
theorem norm_shifted_vertical_le {δ a b σ H η M : ℝ} (t : ℝ)
    (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ 2 * a)
    (hσ : 0 < σ) (hσ₁ : σ ≤ 1) (hη : 0 < η) (hη' : η ≤ 1 / 2)
    (hH : 0 < H) (ht : H < |t|) (hM : 0 ≤ M)
    (hz : ∀ s ∈ (Icc (-η) σ ×ℂ Icc (-H) H), riemannZeta (zetaAnchor t + s) ≠ 0)
    (h : ∀ s ∈ (Icc (-η) σ ×ℂ Icc (-H) H),
      ‖-deriv riemannZeta (zetaAnchor t + s) / riemannZeta (zetaAnchor t + s)‖ ≤ M) :
    ‖VIntegral' (integrand t δ a b) σ (-H) H‖ ≤
      60 * Real.pi * a ^ (-η) * M / (δ * η) +
      30 * a ^ σ * M * (σ + η) / (δ * H ^ 2) := by
  have hlσ : -η ≤ σ := by linarith
  have hLH : -H ≤ H := by linarith
  have hleft := norm_left_edge t hδ hδ₁ (zero_lt_one.trans_le ha) hab hb hη hη' hH hM
    (fun u hu => h _ (by simpa [Complex.mem_reProdIm] using
      (show -η ∈ Icc (-η) σ ∧ u ∈ Icc (-H) H from ⟨⟨le_rfl, hlσ⟩, hu⟩)))
  have htop := norm_horizontal_edge t hδ hδ₁ ha hab hb hσ₁ hlσ hH
    (abs_of_pos hH) hM (fun x hx => h _ (by simpa [Complex.mem_reProdIm] using
      (show x ∈ Icc (-η) σ ∧ H ∈ Icc (-H) H from ⟨hx, ⟨hLH, le_rfl⟩⟩)))
  have hbot := norm_horizontal_edge t hδ hδ₁ ha hab hb hσ₁ hlσ hH
    (show |-H| = H by rw [abs_neg, abs_of_pos hH]) hM
    (fun x hx => h _ (by simpa [Complex.mem_reProdIm] using
      (show x ∈ Icc (-η) σ ∧ -H ∈ Icc (-H) H from ⟨hx, ⟨le_rfl, hLH⟩⟩)))
  have hnorm : ‖(1 / (2 * (Real.pi : ℂ) * I) : ℂ)‖ ≤ 1 := by
    rw [norm_div, norm_one, norm_mul, norm_I, mul_one, norm_mul, Complex.norm_ofNat,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    exact (div_le_one (by positivity)).2 (by linarith [Real.pi_gt_three])
  rw [VIntegral', norm_smul]
  calc
    _ ≤ ‖VIntegral (integrand t δ a b) σ (-H) H‖ :=
      mul_le_of_le_one_left (norm_nonneg _) hnorm
    _ ≤ _ := by
      rw [vertical_shift_on_rectangle t hδ.ne' (by linarith) (by linarith) hH.le ht hz]
      refine (norm_sub_le _ _).trans ?_
      refine (add_le_add (norm_add_le
        (VIntegral (integrand t δ a b) (-η) (-H) H)
        (HIntegral (integrand t δ a b) (-η) σ H)) le_rfl).trans ?_
      exact (add_le_add (add_le_add hleft htop) hbot).trans_eq (by ring)

/-- An explicit bound on the smoothed Mangoldt sum once bounds for the
zeta logarithmic derivative on the right line and zero-free rectangle are given. -/
theorem norm_smoothed_mangoldt_le {δ a b σ H η R M : ℝ} (t : ℝ)
    (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ 2 * a)
    (hσ : 0 < σ) (hσ₁ : σ ≤ 1) (hη : 0 < η) (hη' : η ≤ 1 / 2)
    (hH : 0 < H) (ht : H < |t|) (hR : 0 ≤ R) (hM : 0 ≤ M)
    (hz : ∀ s ∈ (Icc (-η) σ ×ℂ Icc (-H) H), riemannZeta (zetaAnchor t + s) ≠ 0)
    (h : ∀ s ∈ (Icc (-η) σ ×ℂ Icc (-H) H),
      ‖-deriv riemannZeta (zetaAnchor t + s) / riemannZeta (zetaAnchor t + s)‖ ≤ M)
    (hr : ∀ u : ℝ, ‖-deriv riemannZeta (zetaAnchor t + (σ + u * I)) /
      riemannZeta (zetaAnchor t + (σ + u * I))‖ ≤ R) :
    ‖smoothPrefix t δ b - smoothPrefix t δ a‖ ≤
      30 * a ^ σ * R / (δ * H) +
      (60 * Real.pi * a ^ (-η) * M / (δ * η) +
       30 * a ^ σ * M * (σ + η) / (δ * H ^ 2)) := by
  have ht' := norm_truncation_error t hδ hδ₁ (zero_lt_one.trans_le ha) hab hb hσ hσ₁ hH hR hr
  have hfin := norm_shifted_vertical_le t hδ hδ₁ ha hab hb hσ hσ₁ hη hη' hH ht hM hz h
  let D := smoothPrefix t δ b - smoothPrefix t δ a
  let J := VIntegral' (integrand t δ a b) σ (-H) H
  calc
    ‖D‖ = ‖(D - J) + J‖ := by rw [sub_add_cancel]
    _ ≤ ‖D - J‖ + ‖J‖ := norm_add_le _ _
    _ ≤ _ := add_le_add ht' hfin

/-- An enlarged zeta zero-free box supplies the derivative estimate on the
whole contour rectangle. It also ensures analyticity for shifting the contour. -/
theorem zeta_box_nonzero_and_bound {σ H η : ℝ} (t : ℝ)
    (hη : 0 < η) (hη' : η ≤ 1 / 16) (hH : 0 ≤ H) (ht : H + 2 ≤ |t|)
    (hσ : σ ≤ 3 * η)
    (hz : ∀ z : ℂ, 1 - 2 * η ≤ z.re → |z.im - t| ≤ H + 3 * η → riemannZeta z ≠ 0) :
    let M := Real.log (7 + 2 * (|t| + H)) + Real.log (1 + 1 / η)
    0 ≤ M ∧
      (∀ s ∈ (Icc (-η) σ ×ℂ Icc (-H) H), riemannZeta (zetaAnchor t + s) ≠ 0) ∧
      (∀ s ∈ (Icc (-η) σ ×ℂ Icc (-H) H),
        ‖-deriv riemannZeta (zetaAnchor t + s) / riemannZeta (zetaAnchor t + s)‖ ≤
          144 * M / η) := by
  let M := Real.log (7 + 2 * (|t| + H)) + Real.log (1 + 1 / η)
  have hM : 0 < M := by
    unfold M
    exact add_pos_of_pos_of_nonneg (Real.log_pos (by linarith [abs_nonneg t]))
      (Real.log_nonneg (by linarith [one_div_pos.mpr hη]))
  change 0 ≤ M ∧ _ ∧ _
  refine ⟨hM.le, ?_, ?_⟩
  · intro s hs
    rw [Complex.mem_reProdIm] at hs
    apply hz
    · simp only [zetaAnchor, add_re, one_re, mul_re, ofReal_re, ofReal_im, I_re, I_im,
        zero_mul, mul_zero, sub_zero, add_zero]
      linarith [hs.1.1]
    · simp only [zetaAnchor, add_im, one_im, mul_im, ofReal_re, ofReal_im, I_re, I_im,
        mul_one, zero_mul, zero_add, add_zero, add_sub_cancel_left]
      exact (abs_le.2 hs.2).trans (by linarith)
  · intro s hs
    rw [Complex.mem_reProdIm] at hs
    let u := t + s.im
    have hsim := abs_le.2 hs.2
    have hu₁ : 2 ≤ |u| := by
      have hh := abs_add_le u (-s.im)
      rw [show u + -s.im = t by dsimp [u]; ring, abs_neg] at hh
      linarith
    have hu₂ : |u| ≤ |t| + H := (abs_add_le _ _).trans (add_le_add le_rfl hsim)
    have hdisk (z : ℂ) (hz' : z ∈ Metric.closedBall 0 (3 * η)) :
        riemannZeta ((1 + η : ℝ) + I * u + z) ≠ 0 := by
      rw [Metric.mem_closedBall, dist_zero_right] at hz'
      apply hz
      · have hzr := abs_le.1 ((Complex.abs_re_le_norm z).trans hz')
        simp
        linarith
      · have hzi := (Complex.abs_im_le_norm z).trans hz'
        have he : ((↑(1 + η : ℝ) : ℂ) + I * (u : ℂ) + z).im - t =
            s.im + z.im := by
          simp [u]
          ring
        rw [he]
        exact (abs_add_le _ _).trans (add_le_add hsim hzi)
    have hm : Real.log (7 + 2 * |u|) + Real.log (1 + 1 / η) ≤ M := by
      unfold M
      gcongr
    have hx : 1 + s.re ∈ Icc (1 - η) (1 + 3 * η) :=
      ⟨by linarith [hs.1.1], by linarith [hs.1.2]⟩
    have hd := norm_zeta_logDeriv_le_at_ordinate hη hη' hu₁ hM hdisk hm hx
    have he : (↑(1 + s.re : ℝ) : ℂ) + I * (u : ℂ) = zetaAnchor t + s := by
      apply Complex.ext <;> simp [zetaAnchor, u, add_assoc]
    rw [he] at hd
    simpa only [neg_div, norm_neg] using hd

/-- Uniform estimate in terms only of right-line parameters and an
enlarged zero-free box. The bound on the rectangle's zeta logarithmic
derivative is proved, not assumed independently. -/
theorem exists_smoothed_mangoldt_bound_of_zero_free_box :
    ∃ C ε : ℝ, 0 ≤ C ∧ 0 < ε ∧
      ∀ t δ a b σ H η : ℝ,
      0 < δ → δ ≤ 1 → 1 ≤ a → a ≤ b → b ≤ 2 * a →
      0 < σ → σ ≤ 1 → σ < ε → σ ≤ 3 * η →
      0 < η → η ≤ 1 / 16 → 0 < H → H + 2 ≤ |t| →
      (∀ z : ℂ, 1 - 2 * η ≤ z.re → |z.im - t| ≤ H + 3 * η → riemannZeta z ≠ 0) →
      let M := 144 * (Real.log (7 + 2 * (|t| + H)) + Real.log (1 + 1 / η)) / η
      ‖smoothPrefix t δ b - smoothPrefix t δ a‖ ≤
        30 * a ^ σ * (1 / σ + C) / (δ * H) +
        (60 * Real.pi * a ^ (-η) * M / (δ * η) +
          30 * a ^ σ * M * (σ + η) / (δ * H ^ 2)) := by
  obtain ⟨C, ε, hC, hε, hR⟩ := norm_zeta_logDeriv_right_line
  refine ⟨C, ε, hC, hε, ?_⟩
  intro t δ a b σ H η hδ hδ₁ ha hab hb hσ hσ₁ hσε hση hη hη' hH ht hz
  let M := Real.log (7 + 2 * (|t| + H)) + Real.log (1 + 1 / η)
  obtain ⟨hM, hz', hbound⟩ := zeta_box_nonzero_and_bound t hη hη' hH.le ht hση hz
  have hM' : 0 ≤ 144 * M / η := by positivity
  have hR' : 0 ≤ 1 / σ + C := add_nonneg (one_div_pos.mpr hσ).le hC
  refine norm_smoothed_mangoldt_le t hδ hδ₁ ha hab hb hσ hσ₁ hη (by linarith)
    hH (by linarith) hR' hM' hz' hbound ?_
  intro u
  have he : zetaAnchor t + ((σ : ℂ) + u * I) =
      1 + (σ : ℂ) + ((↑(t + u) : ℂ) * I) := by
    simp only [zetaAnchor, Complex.ofReal_add]
    ring
  rw [he]
  exact hR σ hσ hσε (t + u)

end Erdos430Sqrt.PerronRamp

/-- info: 'Erdos430Sqrt.PerronRamp.norm_shifted_vertical_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Erdos430Sqrt.PerronRamp.norm_shifted_vertical_le
/-- info: 'Erdos430Sqrt.PerronRamp.norm_smoothed_mangoldt_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Erdos430Sqrt.PerronRamp.norm_smoothed_mangoldt_le

/-- info: 'Erdos430Sqrt.PerronRamp.zeta_box_nonzero_and_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Erdos430Sqrt.PerronRamp.zeta_box_nonzero_and_bound
/-- info: 'Erdos430Sqrt.PerronRamp.exists_smoothed_mangoldt_bound_of_zero_free_box' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Erdos430Sqrt.PerronRamp.exists_smoothed_mangoldt_bound_of_zero_free_box
