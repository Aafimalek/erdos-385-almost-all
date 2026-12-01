module

public import PrimeNumberTheoremAnd.StrongPNT
public import Mathlib.NumberTheory.LSeries.Dirichlet

@[expose] public section

noncomputable section

open Complex Set Asymptotics

namespace Erdos430Sqrt.PerronRamp

/-- A logarithmic derivative estimate on a zero-free disk, from an upper bound
throughout the disk and a reciprocal bound at its center. -/
theorem norm_logDeriv_le_on_disk {B : ℂ → ℂ} {η U A M : ℝ} {w : ℂ}
    (hη : 0 < η) (hM : 0 < M)
    (ha : AnalyticOnNhd ℂ B (Metric.closedBall 0 (3 * η)))
    (hn : ∀ w ∈ Metric.closedBall 0 (3 * η), B w ≠ 0)
    (hupper : ∀ w ∈ Metric.ball 0 (3 * η), ‖B w‖ ≤ U)
    (hlower : ‖(B 0)⁻¹‖ ≤ A)
    (hlog : Real.log U + Real.log A ≤ M)
    (hw : w ∈ Metric.closedBall 0 (2 * η)) :
    ‖deriv B w / B w‖ ≤ 144 * M / η := by
  obtain ⟨J, hJ, hJ0, hJd, hJre⟩ := LogOfAnalyticFunction
    (r := 2 * η) (by positivity) (by linarith) ha hn
  have hJup (z : ℂ) (hz : z ∈ Metric.ball 0 (3 * η)) : (J z).re ≤ M := by
    rw [← hJre z hz]
    have hu := Real.log_le_log (norm_pos_iff.mpr (hn z (Metric.ball_subset_closedBall hz)))
      (hupper z hz)
    have h0 : B 0 ≠ 0 := hn 0 (Metric.mem_closedBall_self (by positivity))
    have hl := Real.log_le_log (norm_pos_iff.mpr (inv_ne_zero h0)) hlower
    rw [norm_inv, Real.log_inv] at hl
    linarith
  rw [← hJd w hw]
  calc
    _ ≤ 16 * M * (3 * η) ^ 2 / (3 * η - 2 * η) ^ 3 :=
      BorelCaratheodoryDeriv hM (by positivity) (by linarith) hJ.analyticOn hJ0 hJup hw
    _ = _ := by rw [show 3 * η - 2 * η = η by ring]; field_simp [hη.ne']; ring

/-- Use the zeta growth bound and disk logarithm to estimate its logarithmic
derivative near the line of absolute convergence. No zero-free strip is claimed. -/
theorem norm_zeta_logDeriv_le_on_disk {η t A M : ℝ} {w : ℂ}
    (hη : 0 < η) (hη' : η ≤ 1 / 16) (ht : 2 ≤ |t|) (hM : 0 < M)
    (hn : ∀ z ∈ Metric.closedBall (0 : ℂ) (3 * η),
      riemannZeta ((1 + η : ℝ) + I * t + z) ≠ 0)
    (hlower : ‖(riemannZeta ((1 + η : ℝ) + I * t))⁻¹‖ ≤ A)
    (hlog : Real.log (7 + 2 * |t|) + Real.log A ≤ M)
    (hw : w ∈ Metric.closedBall 0 (2 * η)) :
    ‖deriv riemannZeta ((1 + η : ℝ) + I * t + w) /
      riemannZeta ((1 + η : ℝ) + I * t + w)‖ ≤ 144 * M / η := by
  let c : ℂ := (1 + η : ℝ) + I * t
  let B : ℂ → ℂ := fun z => riemannZeta (c + z)
  have hp (z : ℂ) (hz : z ∈ Metric.closedBall 0 (3 * η)) : c + z ≠ 1 := by
    rw [Metric.mem_closedBall, dist_zero_right] at hz
    intro hh
    have hi := congrArg Complex.im hh
    have hc : t + z.im = 0 := by simpa [c] using hi
    have hz' := (Complex.abs_im_le_norm z).trans hz
    rw [show z.im = -t by linarith, abs_neg] at hz'
    linarith
  have ha : AnalyticOnNhd ℂ B (Metric.closedBall 0 (3 * η)) := by
    intro z hz
    exact (analyticAt_riemannZeta (hp z hz)).comp ((analyticAt_const (v := c)).add analyticAt_id)
  have hupper (z : ℂ) (hz : z ∈ Metric.ball 0 (3 * η)) : ‖B z‖ ≤ 7 + 2 * |t| := by
    rw [Metric.mem_ball, dist_zero_right] at hz
    let u : ℂ := z + (↑(η - 1 / 2 : ℝ) : ℂ)
    have hu : ‖u‖ ≤ 1 := by
      have he : ‖(↑(η - 1 / 2 : ℝ) : ℂ)‖ = 1 / 2 - η := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
        ring
      have h := norm_add_le z (↑(η - 1 / 2 : ℝ) : ℂ)
      rw [he] at h
      linarith
    have he : c + z = u + 3 / 2 + I * t := by
      simp only [c, u, ofReal_add, ofReal_sub, ofReal_div, ofReal_one, ofReal_ofNat]
      ring
    simpa only [B, he] using GlobalBound hu ht
  have hder : deriv B w = deriv riemannZeta (c + w) := by
    have hd := (differentiableAt_riemannZeta (hp w
      (Metric.closedBall_subset_closedBall (show 2 * η ≤ 3 * η by linarith) hw))).hasDerivAt
    simpa only [B, Function.comp_def, id_eq, one_mul, mul_one] using (hd.comp w
      ((hasDerivAt_id w).const_add c)).deriv
  have hv := norm_logDeriv_le_on_disk hη
    hM ha hn hupper (by simpa only [B, add_zero, c] using hlower) hlog hw
  simpa only [hder, B, c] using hv

/-- In the half-plane of absolute convergence the reciprocal zeta function
is dominated by the positive Dirichlet series at the same real part. -/
theorem norm_inv_zeta_le_series {s : ℂ} (hs : 1 < s.re) :
    ‖(riemannZeta s)⁻¹‖ ≤ ∑' n : ℕ, 1 / (n : ℝ) ^ s.re := by
  have hprod := ArithmeticFunction.LSeries_zeta_mul_Lseries_moebius hs
  rw [ArithmeticFunction.LSeries_zeta_eq_riemannZeta hs] at hprod
  let μC : ℕ → ℂ := fun n => (ArithmeticFunction.moebius n : ℂ)
  change riemannZeta s * LSeries μC s = 1 at hprod
  have hnζ : riemannZeta s ≠ 0 := by
    intro h
    simp [h] at hprod
  have hinv : (riemannZeta s)⁻¹ = LSeries μC s := by
    calc
      _ = (riemannZeta s)⁻¹ * (riemannZeta s * LSeries μC s) := by rw [hprod, mul_one]
      _ = _ := by rw [← mul_assoc, inv_mul_cancel₀ hnζ, one_mul]
  have hsum : LSeriesSummable μC s := ArithmeticFunction.LSeriesSummable_moebius_iff.mpr hs
  rw [hinv, LSeries]
  refine (norm_tsum_le_tsum_norm hsum.norm).trans ?_
  refine hsum.norm.tsum_le_tsum (fun n => ?_) (Real.summable_one_div_nat_rpow.mpr hs)
  rcases eq_or_ne n 0 with rfl | hn
  · simp
    positivity
  have hpos : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  rw [LSeries.term_of_ne_zero hn, norm_div, ← Complex.ofReal_natCast,
    Complex.norm_cpow_eq_rpow_re_of_pos hpos]
  refine div_le_div_of_nonneg_right ?_ (Real.rpow_nonneg hpos.le _)
  have h := ArithmeticFunction.abs_moebius_le_one (n := n)
  simpa [μC] using (show (↑|ArithmeticFunction.moebius n| : ℝ) ≤ 1 by exact_mod_cast h)


open MeasureTheory

set_option maxHeartbeats 800000 in
private theorem real_zeta_series_bound {r : ℝ} (hr : 1 < r) :
    (∑' n : ℕ, 1 / (n : ℝ) ^ r) ≤ 1 + 1 / (r - 1) := by
  have hs : Summable (fun n : ℕ => 1 / (n : ℝ) ^ r) :=
    Real.summable_one_div_nat_rpow.mpr hr
  have h₁ := AntitoneOn.tsum_comp_add_le_integral (f := fun x : ℝ => x ^ (-r)) 1
    (fun x hx y _ hxy => Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le (by simpa only [Nat.cast_one] using mem_Ici.mp hx))
      hxy (by linarith))
    (integrableOn_Ioi_rpow_of_lt (by linarith) (by norm_num))
    (fun x hx => Real.rpow_nonneg (show 0 ≤ x by have h := mem_Ioi.mp hx; norm_num at h; linarith) _)
  rw [integral_Ioi_rpow_of_lt (by linarith) (by norm_num), Nat.cast_one,
    Real.one_rpow] at h₁
  have h₂ : (∑' n : ℕ, 1 / ((n + 1 + 1 : ℕ) : ℝ) ^ r) ≤ 1 / (r - 1) := by
    have hl (n : ℕ) : 1 / ((n + 1 + 1 : ℕ) : ℝ) ^ r =
        ((n + 1 + 1 : ℕ) : ℝ) ^ (-r) := by
      rw [Real.rpow_neg (by positivity), one_div]
    simp_rw [hl]
    refine h₁.trans_eq ?_
    rw [show -r + 1 = -(r - 1) by ring, div_neg, neg_div, neg_neg]
  have hzero : 1 / (0 : ℝ) ^ r = 0 := by
    rw [Real.zero_rpow (by linarith : r ≠ 0), div_zero]
  have hs₁ : Summable (fun n : ℕ => 1 / ((n + 1 : ℕ) : ℝ) ^ r) :=
    hs.comp_injective (fun _ _ h => Nat.succ.inj h)
  have hs₂ : Summable (fun n : ℕ => 1 / ((n + 1 + 1 : ℕ) : ℝ) ^ r) :=
    hs₁.comp_injective (fun _ _ h => Nat.succ.inj h)
  rw [tsum_eq_zero_add' hs₁, Nat.cast_zero, hzero, zero_add, tsum_eq_zero_add' hs₂]
  simpa only [zero_add, Nat.cast_one, Real.one_rpow, div_one] using
    add_le_add_right h₂ 1

/-- A uniform bound for the reciprocal of zeta to the right of one. -/
theorem norm_inv_zeta_le_one_add_inv {s : ℂ} (hs : 1 < s.re) :
    ‖(riemannZeta s)⁻¹‖ ≤ 1 + 1 / (s.re - 1) :=
  (norm_inv_zeta_le_series hs).trans (real_zeta_series_bound hs)

/-- The disk bound with the central reciprocal estimated explicitly. -/
theorem norm_zeta_logDeriv_le_of_nonvanishing {η t M : ℝ} {w : ℂ}
    (hη : 0 < η) (hη' : η ≤ 1 / 16) (ht : 2 ≤ |t|) (hM : 0 < M)
    (hn : ∀ z ∈ Metric.closedBall (0 : ℂ) (3 * η),
      riemannZeta ((1 + η : ℝ) + I * t + z) ≠ 0)
    (hlog : Real.log (7 + 2 * |t|) + Real.log (1 + 1 / η) ≤ M)
    (hw : w ∈ Metric.closedBall 0 (2 * η)) :
    ‖deriv riemannZeta ((1 + η : ℝ) + I * t + w) /
      riemannZeta ((1 + η : ℝ) + I * t + w)‖ ≤ 144 * M / η := by
  refine norm_zeta_logDeriv_le_on_disk hη hη' ht hM hn ?_ hlog hw
  have hpos : 1 < (↑(1 + η : ℝ) + I * (t : ℂ)).re := by simpa using hη
  simpa using norm_inv_zeta_le_one_add_inv hpos


/-- A real-coordinate interface for the bound on the translated disk. -/
theorem norm_zeta_logDeriv_le_at_ordinate {η t M x : ℝ}
    (hη : 0 < η) (hη' : η ≤ 1 / 16) (ht : 2 ≤ |t|) (hM : 0 < M)
    (hn : ∀ z ∈ Metric.closedBall (0 : ℂ) (3 * η),
      riemannZeta ((1 + η : ℝ) + I * t + z) ≠ 0)
    (hlog : Real.log (7 + 2 * |t|) + Real.log (1 + 1 / η) ≤ M)
    (hx : x ∈ Icc (1 - η) (1 + 3 * η)) :
    ‖deriv riemannZeta ((x : ℂ) + I * t) /
      riemannZeta ((x : ℂ) + I * t)‖ ≤ 144 * M / η := by
  let w : ℂ := (↑(x - (1 + η) : ℝ) : ℂ)
  have hw : w ∈ Metric.closedBall 0 (2 * η) := by
    rw [Metric.mem_closedBall, dist_zero_right]
    change ‖(↑(x - (1 + η) : ℝ) : ℂ)‖ ≤ 2 * η
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have here : (↑(1 + η : ℝ) : ℂ) + I * t + w = (x : ℂ) + I * t := by
    simp only [w, ofReal_sub, ofReal_add, ofReal_one]
    ring
  simpa only [here] using norm_zeta_logDeriv_le_of_nonvanishing hη hη' ht hM hn hlog hw


/-- A uniform bound on the line of absolute convergence as it approaches the pole. -/
theorem norm_zeta_logDeriv_right_line :
    ∃ C ε : ℝ, 0 ≤ C ∧ 0 < ε ∧ ∀ σ : ℝ, 0 < σ → σ < ε → ∀ u : ℝ,
      ‖-deriv riemannZeta (1 + (σ : ℂ) + u * I) /
        riemannZeta (1 + (σ : ℂ) + u * I)‖ ≤ 1 / σ + C := by
  obtain ⟨C, hC⟩ := riemannZetaLogDerivResidueBigO.bound
  obtain ⟨ε, hε, hs⟩ := Metric.mem_nhdsWithin_iff.mp hC
  refine ⟨max C 0, ε, le_max_right _ _, hε, fun σ hσ hσε u => ?_⟩
  have hσmem : (1 + (σ : ℂ)) ∈ Metric.ball (1 : ℂ) ε ∩ {(1 : ℂ)}ᶜ := by
    simp only [mem_inter_iff, Metric.mem_ball, dist_self_add_left, norm_real, Real.norm_eq_abs,
      mem_compl_iff, mem_singleton_iff, add_eq_left, ofReal_eq_zero, abs_of_pos hσ]
    exact ⟨hσε, hσ.ne'⟩
  have h := hs hσmem
  simp only [Pi.sub_apply, Pi.div_apply, Pi.neg_apply, Pi.one_apply, norm_one, mul_one,
    mem_ofPred_eq, add_sub_cancel_left] at h
  have d := dlog_riemannZeta_bdd_on_vertical_lines_explicit (σ₀ := 1 + σ) (by linarith) u
  push_cast at d
  convert d.trans ?_ using 1
  rw [← norm_neg, ← neg_div]
  calc
    _ = ‖(-deriv riemannZeta (1 + (σ : ℂ)) /
          riemannZeta (1 + (σ : ℂ)) - (σ : ℂ)⁻¹) + (σ : ℂ)⁻¹‖ := by
      rw [sub_add_cancel]
    _ ≤ C + 1 / σ := by
      refine (norm_add_le _ _).trans (add_le_add h ?_)
      rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hσ, one_div]
    _ ≤ _ := by
      linarith [le_max_left C 0]

end Erdos430Sqrt.PerronRamp

/-- info: 'Erdos430Sqrt.PerronRamp.norm_logDeriv_le_on_disk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Erdos430Sqrt.PerronRamp.norm_logDeriv_le_on_disk

/-- info: 'Erdos430Sqrt.PerronRamp.norm_zeta_logDeriv_le_on_disk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Erdos430Sqrt.PerronRamp.norm_zeta_logDeriv_le_on_disk

/-- info: 'Erdos430Sqrt.PerronRamp.norm_inv_zeta_le_series' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Erdos430Sqrt.PerronRamp.norm_inv_zeta_le_series

/-- info: 'Erdos430Sqrt.PerronRamp.norm_zeta_logDeriv_le_of_nonvanishing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Erdos430Sqrt.PerronRamp.norm_zeta_logDeriv_le_of_nonvanishing

/-- info: 'Erdos430Sqrt.PerronRamp.norm_zeta_logDeriv_le_at_ordinate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Erdos430Sqrt.PerronRamp.norm_zeta_logDeriv_le_at_ordinate

/-- info: 'Erdos430Sqrt.PerronRamp.norm_zeta_logDeriv_right_line' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Erdos430Sqrt.PerronRamp.norm_zeta_logDeriv_right_line
