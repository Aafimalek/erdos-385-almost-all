module

public import PerronInversion
public import Mathlib.NumberTheory.LSeries.Dirichlet

@[expose] public section

noncomputable section

open Complex MeasureTheory

namespace Erdos430Sqrt.PerronRamp

private theorem norm_LSeries_term_of_re_eq (f : ℕ → ℂ) (s z : ℂ) (h : s.re = z.re)
    (n : ℕ) : ‖LSeries.term f s n‖ = ‖LSeries.term f z n‖ := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  have hpos : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  simp only [LSeries.term_of_ne_zero hn, norm_div, ← Complex.ofReal_natCast,
    Complex.norm_cpow_eq_rpow_re_of_pos hpos, h]

private theorem continuous_LSeries_term (f : ℕ → ℂ) (s₀ : ℂ) (n : ℕ) :
    Continuous (fun u : ℝ => LSeries.term f (s₀ + u * I) n) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simpa only [LSeries.term_zero] using (continuous_const : Continuous (fun _ : ℝ => (0 : ℂ)))
  have hc : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  simp only [LSeries.term_of_ne_zero hn, Complex.cpow_def_of_ne_zero hc]
  apply Continuous.div (by fun_prop) (by fun_prop)
  intro u
  apply Complex.exp_ne_zero

/-- Absolute Dirichlet convergence on the line suffices for termwise integration
against any integrable kernel. -/
theorem integral_LSeries_mul_eq_tsum {f : ℕ → ℂ} {s₀ : ℂ}
    (hf : LSeriesSummable f s₀) {K : ℝ → ℂ} (hK : Integrable K) :
    (∫ u : ℝ, K u * LSeries f (s₀ + u * I)) =
      ∑' n, ∫ u : ℝ, K u * LSeries.term f (s₀ + u * I) n := by
  have hn (n : ℕ) (u : ℝ) :
      ‖LSeries.term f (s₀ + u * I) n‖ = ‖LSeries.term f s₀ n‖ :=
    norm_LSeries_term_of_re_eq f _ _ (by simp) _
  have hI (n : ℕ) : Integrable (fun u : ℝ => K u * LSeries.term f (s₀ + u * I) n) := by
    apply Integrable.mono' (hK.norm.mul_const ‖LSeries.term f s₀ n‖)
    · exact hK.aestronglyMeasurable.mul (continuous_LSeries_term f s₀ n).aestronglyMeasurable
    · exact ae_of_all _ (fun u => by simp [hn])
  have he (n : ℕ) : (∫ u : ℝ, ‖K u * LSeries.term f (s₀ + u * I) n‖) =
      (∫ u : ℝ, ‖K u‖) * ‖LSeries.term f s₀ n‖ := by simp [hn, integral_mul_const]
  have hS : Summable (fun n => ∫ u : ℝ, ‖K u * LSeries.term f (s₀ + u * I) n‖) := by
    simp_rw [he]
    exact hf.norm.mul_left _
  rw [integral_tsum_of_summable_integral_norm hI hS]
  congr with u
  simp [LSeries, tsum_mul_left]


open Finset

/-- The kernel is integrable along any positive vertical line. -/
theorem integrable_kernel_line {δ a b σ : ℝ}
    (hδ : 0 < δ) (ha : 0 < a) (hb : 0 < b) (hσ : 0 < σ) :
    Integrable (fun u : ℝ => kernel δ a b (σ + u * I)) := by
  have hD : 0 < 1 + δ := by linarith
  have hI {x : ℝ} (hx : 0 < x) : Integrable (fun u : ℝ => Perron.f x (σ + u * I)) :=
    Perron.isIntegrable hx hσ.ne' (by linarith)
  have hB := ((hI (mul_pos hD hb)).const_mul (↑(1 + δ) : ℂ)).sub (hI hb)
  have hA := ((hI (mul_pos hD ha)).const_mul (↑(1 + δ) : ℂ)).sub (hI ha)
  apply ((hB.sub hA).const_mul ((δ : ℂ)⁻¹)).congr
  apply ae_of_all
  intro u
  let s : ℂ := σ + u * I
  have hs : s ≠ 0 := by
    intro h
    have hh := congrArg Complex.re h
    have h' : σ = 0 := by simpa [s] using hh
    exact hσ.ne' h'
  change ((δ : ℂ)⁻¹) *
    (((↑(1 + δ) : ℂ) * Perron.f ((1 + δ) * b) s - Perron.f b s) -
      ((↑(1 + δ) : ℂ) * Perron.f ((1 + δ) * a) s - Perron.f a s)) = kernel δ a b s
  rw [kernel_eq_of_ne_zero hs, endpointPower_eq_cpow ha, endpointPower_eq_cpow hb,
    endpointPower_eq_cpow hD]
  have hm (x : ℝ) (hx : 0 < x) :
      (↑((1 + δ) * x) : ℂ) ^ s = (1 + (δ : ℂ)) ^ s * (x : ℂ) ^ s := by
    simpa only [Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_one] using
      Complex.mul_cpow_ofReal_nonneg hD.le hx.le s
  simp only [Perron.f, hm a ha, hm b hb, Complex.ofReal_add, Complex.ofReal_one,
    div_eq_mul_inv, mul_inv_rev]
  ring

/-** The zeta argument before adding the contour variable. -/
def zetaAnchor (t : ℝ) : ℂ := 1 + t * I

private def vm (n : ℕ) : ℂ := (ArithmeticFunction.vonMangoldt n : ℂ)

private theorem vm_term_eq (t : ℝ) (s : ℂ) (n : ℕ) :
    LSeries.term vm (zetaAnchor t + s) n = coeff t n * (n : ℂ) ^ (-s) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [coeff]
  have hpos : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hc : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  have hphase : PrimeAbel.phase t n = (n : ℂ) ^ (-((t : ℂ) * I)) := by
    rw [PrimeAbel.phase, Complex.cpow_def_of_ne_zero hc]
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_log hpos.le]
    ring_nf
  rw [LSeries.term_of_ne_zero hn, coeff, hphase, zetaAnchor, Complex.cpow_add _ _ hc,
    Complex.cpow_add _ _ hc, Complex.cpow_one, Complex.cpow_neg, Complex.cpow_neg]
  simp only [vm, div_eq_mul_inv, mul_inv_rev]
  ring

/-- On the positive line, the complete zeta log derivative inverts to the
difference of two finite smoothed von Mangoldt prefixes. -/
theorem vertical_kernel_zeta {δ a b σ : ℝ} (t : ℝ)
    (hδ : 0 < δ) (ha : 0 < a) (hab : a ≤ b) (hσ : 0 < σ) :
    VerticalIntegral' (fun s => kernel δ a b s *
      (- deriv riemannZeta (zetaAnchor t + s) / riemannZeta (zetaAnchor t + s))) σ =
      smoothPrefix t δ b - smoothPrefix t δ a := by
  have hb := ha.trans_le hab
  have hD : 0 < 1 + δ := by linarith
  have hfin : ⌊(1 + δ) * a⌋₊ ≤ ⌊(1 + δ) * b⌋₊ :=
    Nat.floor_mono (mul_le_mul_of_nonneg_left hab hD.le)
  let w : ℝ → ℂ := fun u => σ + u * I
  have hz (u : ℝ) : zetaAnchor t + w u = (zetaAnchor t + (σ : ℂ)) + u * I := by simp [w, add_assoc]
  have hRe (u : ℝ) : 1 < (zetaAnchor t + w u).re := by simpa [zetaAnchor, w] using hσ
  have hc : 1 < (zetaAnchor t + (σ : ℂ)).re := by simpa [zetaAnchor] using hσ
  have hs : LSeriesSummable vm (zetaAnchor t + (σ : ℂ)) :=
    ArithmeticFunction.LSeriesSummable_vonMangoldt hc
  let μ : ℂ := (1 / (2 * (Real.pi : ℂ) * I)) * I
  have hnorm (g : ℂ → ℂ) : VerticalIntegral' g σ = μ * (∫ u : ℝ, g (w u)) := by
    simp only [VerticalIntegral', VerticalIntegral, smul_eq_mul, μ, w, mul_assoc]
  have huv :
      (∫ u : ℝ, kernel δ a b (w u) * (-deriv riemannZeta (zetaAnchor t + w u) /
        riemannZeta (zetaAnchor t + w u))) =
      ∑' n, ∫ u : ℝ, kernel δ a b (w u) * LSeries.term vm (zetaAnchor t + w u) n := by
    simp_rw [← ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div (hRe _), hz]
    exact integral_LSeries_mul_eq_tsum hs (integrable_kernel_line hδ ha hb hσ)
  have hterm (n : ℕ) :
      μ * (∫ u : ℝ, kernel δ a b (w u) * LSeries.term vm (zetaAnchor t + w u) n) =
        coeff t n * (↑(cutoff δ b n - cutoff δ a n) : ℂ) := by
    by_cases hn : n = 0
    · subst n
      simp [coeff]
    have hn' : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    simp_rw [vm_term_eq, mul_left_comm (kernel δ a b _), integral_const_mul]
    rw [mul_left_comm]
    rw [← hnorm (fun s => kernel δ a b s * (n : ℂ) ^ (-s))]
    rw [← Complex.ofReal_natCast, vertical_kernel_monomial hδ ha hb hn' hσ]
  rw [hnorm, huv, ← tsum_mul_left]
  simp_rw [hterm]
  rw [tsum_eq_sum (s := Ioc 0 ⌊(1 + δ) * b⌋₊)]
  · simp only [Complex.ofReal_sub, mul_sub, sum_sub_distrib, smoothPrefix]
    congr 1
    exact (sum_subset (Ioc_subset_Ioc_right hfin) fun n hnb hna => by
      have hn : (1 + δ) * a < (n : ℝ) := by
        apply (Nat.floor_lt (mul_nonneg hD.le ha.le)).mp
        exact lt_of_not_ge fun h => hna (mem_Ioc.mpr ⟨(mem_Ioc.mp hnb).1, h⟩)
      rw [cutoff_eq_zero hδ ha hn.le, Complex.ofReal_zero, mul_zero]).symm
  · intro n hn
    by_cases h0 : n = 0
    · simp [h0, coeff]
    have hb' : (1 + δ) * b < (n : ℝ) := by
      apply (Nat.floor_lt (mul_nonneg hD.le hb.le)).mp
      exact lt_of_not_ge fun h => hn (mem_Ioc.mpr ⟨Nat.pos_of_ne_zero h0, h⟩)
    have ha' : (1 + δ) * a ≤ (n : ℝ) :=
      (mul_le_mul_of_nonneg_left hab hD.le).trans hb'.le
    rw [cutoff_eq_zero hδ ha ha', cutoff_eq_zero hδ hb hb'.le, sub_self, ofReal_zero, mul_zero]

end Erdos430Sqrt.PerronRamp


/-- info: 'Erdos430Sqrt.PerronRamp.integral_LSeries_mul_eq_tsum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Erdos430Sqrt.PerronRamp.integral_LSeries_mul_eq_tsum

/-- info: 'Erdos430Sqrt.PerronRamp.integrable_kernel_line' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Erdos430Sqrt.PerronRamp.integrable_kernel_line

/-- info: 'Erdos430Sqrt.PerronRamp.vertical_kernel_zeta' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Erdos430Sqrt.PerronRamp.vertical_kernel_zeta
