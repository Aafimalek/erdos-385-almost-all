module

public import PerronRamp
public import PrimeNumberTheoremAnd.PerronFormula
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

open Complex MeasureTheory Filter Set
open scoped Topology

noncomputable section

namespace Erdos430Sqrt.PerronRamp

private theorem vertical_one {σ : ℝ} (hσ : 0 < σ) :
    VerticalIntegral (Perron.f 1) σ = 0 := by
  let g : ℝ → ℝ → ℂ := fun r t => Perron.f r (σ + t * I)
  have hr : ∀ᶠ r : ℝ in 𝓝[<] 1, r ∈ Ioo 0 1 :=
    (Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1))
  have hI {r : ℝ} (hr0 : 0 < r) : Integrable (g r) := by
    exact Perron.isIntegrable hr0 hσ.ne' (by linarith)
  have hv : Tendsto (fun r => ∫ t, g r t) (𝓝[<] 1) (𝓝 (∫ t, g 1 t)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun t => ‖g 1 t‖) ?_ ?_
      (hI one_pos).norm ?_
    · exact hr.mono fun r h => (hI h.1).aestronglyMeasurable
    · filter_upwards [hr] with r h
      apply ae_of_all
      intro t
      simp only [g, Perron.f, norm_div, Complex.norm_cpow_eq_rpow_re_of_pos h.1,
        Complex.ofReal_one, one_cpow, norm_one]
      refine div_le_div_of_nonneg_right ?_ (norm_nonneg _)
      rw [show ((σ : ℂ) + t * I).re = σ by simp]
      exact Real.rpow_le_one h.1.le h.2.le hσ.le
    · apply ae_of_all
      intro t
      have hc : ContinuousAt (fun r : ℝ => (r : ℂ) ^ ((σ : ℂ) + t * I)) 1 :=
        (continuousAt_cpow_const
          (Complex.ofReal_mem_slitPlane.2 one_pos)).comp Complex.continuous_ofReal.continuousAt
      exact (hc.div_const _).continuousWithinAt
  have hterm : Tendsto (fun r => ∫ t, g r t) (𝓝[<] 1) (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [hr] with r h
    have hp := Perron.formulaLtOne h.1 h.2 hσ
    change I * (∫ t, g r t) = 0 at hp
    exact ((mul_eq_zero.mp hp).resolve_left I_ne_zero).symm
  have hz := tendsto_nhds_unique hv hterm
  change I * (∫ t, g 1 t) = 0
  rw [hz, mul_zero]

/-- Integrated Perron inversion, including the endpoint where the ratio is one. -/
theorem vertical_triangular {r σ : ℝ} (hr : 0 < r) (hσ : 0 < σ) :
    VerticalIntegral' (Perron.f r) σ = (↑(max 0 (1 - 1 / r)) : ℂ) := by
  rcases lt_trichotomy r 1 with h | rfl | h
  · have hz : 1 - 1 / r ≤ 0 :=
      sub_nonpos.mpr ((le_div_iff₀ hr).2 (by simpa using h.le))
    rw [VerticalIntegral', Perron.formulaLtOne hr h hσ, smul_zero, max_eq_left hz, ofReal_zero]
  · rw [VerticalIntegral', vertical_one hσ, smul_zero]
    norm_num
  · have hp : 0 ≤ 1 - 1 / r :=
      sub_nonneg.mpr ((div_le_iff₀ hr).2 (by simpa using h.le))
    rw [max_eq_right hp, Perron.formulaGtOne h hσ]
    push_cast
    simp

private theorem vertical_sub {f g : ℂ → ℂ} {σ : ℝ}
    (hf : Integrable (fun t : ℝ => f (σ + t * I)))
    (hg : Integrable (fun t : ℝ => g (σ + t * I))) :
    VerticalIntegral' (fun s => f s - g s) σ =
      VerticalIntegral' f σ - VerticalIntegral' g σ := by
  simp only [VerticalIntegral', VerticalIntegral, integral_sub hf hg, smul_sub]

private theorem vertical_mul (c : ℂ) (f : ℂ → ℂ) (σ : ℝ) :
    VerticalIntegral' (fun s => c * f s) σ = c * VerticalIntegral' f σ := by
  change (1 / (2 * (Real.pi : ℂ) * I)) *
      (I * (∫ t : ℝ, c * f (σ + t * I))) =
    c * ((1 / (2 * (Real.pi : ℂ) * I)) * (I * (∫ t : ℝ, f (σ + t * I))))
  rw [integral_const_mul]
  ring

private theorem triangular_div {x y σ : ℝ} (hx : 0 < x) (hy : 0 < y) (hσ : 0 < σ) :
    VerticalIntegral' (Perron.f (x / y)) σ = (↑(max 0 (1 - y / x)) : ℂ) := by
  rw [vertical_triangular (div_pos hx hy) hσ, one_div_div]

/-- Exact inversion of the ramp kernel against a single Dirichlet monomial.
This includes the boundary case of an integer exactly at a smoothing endpoint. -/
theorem vertical_kernel_monomial {δ a b y σ : ℝ}
    (hδ : 0 < δ) (ha : 0 < a) (hb : 0 < b) (hy : 0 < y) (hσ : 0 < σ) :
    VerticalIntegral' (fun s => kernel δ a b s * (y : ℂ) ^ (-s)) σ =
      (↑(cutoff δ b y - cutoff δ a y) : ℂ) := by
  have hδC : (δ : ℂ) ≠ 0 := by exact_mod_cast hδ.ne'
  have hD : 0 < 1 + δ := by linarith
  let R : ℝ → ℂ → ℂ := fun x s =>
    (↑(1 + δ) : ℂ) * Perron.f ((1 + δ) * x / y) s - Perron.f (x / y) s
  have hi {x : ℝ} (hx : 0 < x) :
      Integrable (fun t : ℝ => R x (σ + t * I)) := by
    exact ((Perron.isIntegrable (div_pos (mul_pos hD hx) hy) hσ.ne' (by linarith)).const_mul
      _).sub (Perron.isIntegrable (div_pos hx hy) hσ.ne' (by linarith))
  have hR {x : ℝ} (hx : 0 < x) :
      VerticalIntegral' (R x) σ = (δ : ℂ) * (cutoff δ x y : ℂ) := by
    unfold R
    rw [vertical_sub ((Perron.isIntegrable (div_pos (mul_pos hD hx) hy) hσ.ne'
        (by linarith)).const_mul _) (Perron.isIntegrable (div_pos hx hy) hσ.ne' (by linarith)),
      vertical_mul, triangular_div (mul_pos hD hx) hy hσ, triangular_div hx hy hσ,
      cutoff_eq_triangular hδ hx]
    push_cast
    field_simp [hδC]
  have hs (t : ℝ) : (σ : ℂ) + t * I ≠ 0 := by
    intro h
    have hh := congrArg Complex.re h
    simp at hh
    exact hσ.ne' hh
  have hpoint {s : ℂ} (hs : s ≠ 0) :
      kernel δ a b s * (y : ℂ) ^ (-s) = ((δ : ℂ)⁻¹) * (R b s - R a s) := by
    rw [kernel_eq_of_ne_zero hs, endpointPower_eq_cpow ha, endpointPower_eq_cpow hb,
      endpointPower_eq_cpow hD]
    simp only [R, ← Perron.f_mul_eq_f (mul_pos hD hb) hy, ← Perron.f_mul_eq_f hb hy,
      ← Perron.f_mul_eq_f (mul_pos hD ha) hy, ← Perron.f_mul_eq_f ha hy, Perron.f,
      Complex.ofReal_add, Complex.ofReal_one]
    have hm (x : ℝ) (hx : 0 < x) :
        (↑((1 + δ) * x) : ℂ) ^ s = (1 + (δ : ℂ)) ^ s * (x : ℂ) ^ s := by
      simpa only [Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_one] using
        Complex.mul_cpow_ofReal_nonneg hD.le hx.le s
    simp only [Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_one] at hm
    simp only [Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_one, hm b hb, hm a ha]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  calc
    _ = VerticalIntegral' (fun s => ((δ : ℂ)⁻¹) * (R b s - R a s)) σ := by
      have he : (∫ t : ℝ, kernel δ a b (σ + t * I) * (y : ℂ) ^ (-(σ + t * I))) =
          ∫ t : ℝ, ((δ : ℂ)⁻¹) * (R b (σ + t * I) - R a (σ + t * I)) :=
        integral_congr_ae (ae_of_all _ fun t => hpoint (hs t))
      simp only [VerticalIntegral', VerticalIntegral, he]
    _ = _ := by
      rw [vertical_mul, vertical_sub (hi hb) (hi ha), hR hb, hR ha]
      push_cast
      field_simp [hδC]


end Erdos430Sqrt.PerronRamp

/-- info: 'Erdos430Sqrt.PerronRamp.vertical_triangular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Erdos430Sqrt.PerronRamp.vertical_triangular
/-- info: 'Erdos430Sqrt.PerronRamp.vertical_kernel_monomial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Erdos430Sqrt.PerronRamp.vertical_kernel_monomial
