module

public import PerronFixedStrip
public import SqrtOneInput

@[expose] public section

open Complex Filter Finset Asymptotics
open scoped Topology

noncomputable section

namespace Erdos430Sqrt

/-- A sufficient upper-band input on a dyadic endpoint interval, with
polynomially bounded normalized frequencies. -/
def DyadicMangoldtHyp : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ a : ℝ in atTop, ∀ b t : ℝ,
    a ≤ b → b ≤ 2 * a → Real.log a ^ 7 < |t| → |t| ≤ a ^ 2 →
    ‖PrimeAbel.mangoldtPrefix t a b‖ ≤ C / Real.log a ^ 3

theorem mangoldt_upper_band_of_dyadic (hD : DyadicMangoldtHyp) :
    MangoldtBandOn (fun a t => Real.log a ^ 7 < |t|) := by
  intro ε hε hε1
  obtain ⟨C, hC, hD⟩ := hD
  obtain ⟨A, hA⟩ := eventually_atTop.1 hD
  let B := max A 0
  have hB : 0 ≤ B := le_max_right _ _
  have hεp : 0 < ε / (256 * Real.pi) := by positivity
  have hlog : ∀ᶠ Y : ℝ in atTop, Real.log Y ^ 2 ≤ ε / (256 * Real.pi) * √Y := by
    have hsm := (isLittleO_log_rpow_rpow_atTop 2 (by norm_num : 0 < (1 / 2 : ℝ))).bound hεp
    filter_upwards [hsm] with Y hh
    change ‖Real.log Y ^ (2 : ℝ)‖ ≤ (ε / (256 * Real.pi)) * ‖Y ^ ((1 : ℝ) / 2)‖ at hh
    simpa only [Real.rpow_two, ← Real.sqrt_eq_rpow, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (Real.log Y)), abs_of_nonneg (Real.sqrt_nonneg Y)] using hh
  refine ⟨C, hC, ?_⟩
  filter_upwards [hlog, eventually_ge_atTop (16 : ℝ), eventually_ge_atTop ((2 * B) ^ 2)]
    with Y hlog hY hYB
  intro w _ hw hcut x hx
  let n : ℕ := ⌈P₁ ε Y⌉₊
  let a : ℝ := (n - 1 : ℕ)
  let t : ℝ := 2 * Real.pi * w
  change x ∈ Set.Icc a (P₂ ε Y) at hx
  have hs4 := sqrtY_ge hε hε1 hY
  have hp₁ := P₁_ge hε hε1 hY
  have hncast : P₁ ε Y ≤ (n : ℝ) := Nat.le_ceil _
  have hn0 : 0 < n := by
    have hp : 0 < P₁ ε Y := by linarith
    exact_mod_cast hp.trans_le hncast
  have hnEq : (n : ℝ) = a + 1 := by
    have hn' : n - 1 + 1 = n := by omega
    change (n : ℝ) = ((n - 1 : ℕ) : ℝ) + 1
    exact_mod_cast hn'.symm
  have haS : √Y / 2 ≤ a := by linarith
  have ha₂ : √Y ^ 2 / 4 ≤ a ^ 2 := by
    have h := pow_le_pow_left₀ (by positivity : 0 ≤ √Y / 2) haS 2
    nlinarith
  have hBs : 2 * B ≤ √Y := by
    calc
      _ = √((2 * B) ^ 2) := (Real.sqrt_sq (by positivity)).symm
      _ ≤ _ := Real.sqrt_le_sqrt hYB
  have haB : A ≤ a := (le_max_left _ _).trans (by linarith)
  have hx' : x ≤ 2 * a := by linarith [hx.2, P₂_le hε hε1 hY]
  have hθ : 0 < θs ε Y := by unfold θs; positivity
  have hw' : |w| * θs ε Y ≤ Real.log Y ^ 2 := (le_div_iff₀ hθ).1 hw
  have hK : |w| ≤ Real.log Y ^ 2 * (32 * √Y) / ε := by
    rw [θs, ← mul_div_assoc] at hw'
    apply (le_div_iff₀ hε).2
    have := (div_le_iff₀ (show 0 < 32 * √Y by positivity)).1 hw'
    nlinarith
  have ht : |t| ≤ a ^ 2 := by
    simp only [t, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2), abs_of_pos Real.pi_pos]
    refine (mul_le_mul_of_nonneg_left hK (by positivity)).trans ?_
    refine le_trans ?_ ha₂
    calc
      (2 * Real.pi) * (Real.log Y ^ 2 * (32 * √Y) / ε) =
          Real.log Y ^ 2 * (64 * Real.pi * √Y / ε) := by ring
      _ ≤ (ε / (256 * Real.pi) * √Y) * (64 * Real.pi * √Y / ε) :=
        mul_le_mul_of_nonneg_right hlog (by positivity)
      _ = √Y ^ 2 / 4 := by
        field_simp [hε.ne', Real.pi_ne_zero]
        ring
  exact hA a haB x t hx.1 hx' hcut ht

end Erdos430Sqrt


namespace Erdos430Sqrt.PerronRamp

/-- The standard Mathlib Riemann-hypothesis proposition implies the
fixed-strip input. Only the much weaker strip is used in the argument. -/
theorem fixed_strip_of_riemannHypothesis (h : RiemannHypothesis) :
    FixedStripNonvanishing := by
  refine ⟨1, ?_⟩
  intro z hz hRe hzero
  have h1 : z ≠ 1 := by
    intro he
    norm_num [he] at hz
  have htriv : ¬∃ n : ℕ, z = -2 * (n + 1) := by
    rintro ⟨n, he⟩
    norm_num [he] at hz
  have hl := h z hzero htriv h1
  linarith

end Erdos430Sqrt.PerronRamp

namespace Erdos385

/-- The sharp square-root-scale almost-all lower bound, conditional only on
zeta nonvanishing in the high part of the fixed right half-plane.
This does not imply a bound for every sufficiently large integer. -/
theorem erdos_385.variants.lb_almost_all_of_fixed_strip
    (hZ : Erdos430Sqrt.PerronRamp.FixedStripNonvanishing)
    (ε : ℝ) (hε : 0 < ε) :
    {n : ℕ | (F n : ℝ) < n + (1 - ε) * √n}.HasDensity 0 :=
  erdos_385.variants.lb_almost_all_of_upper_mangoldt
    (Erdos430Sqrt.mangoldt_upper_band_of_dyadic
      (Erdos430Sqrt.PerronRamp.mangoldt_dyadic_of_fixed_strip hZ)) ε hε

end Erdos385

/-- info: 'Erdos430Sqrt.mangoldt_upper_band_of_dyadic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Erdos430Sqrt.mangoldt_upper_band_of_dyadic
/-- info: 'Erdos385.erdos_385.variants.lb_almost_all_of_fixed_strip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Erdos385.erdos_385.variants.lb_almost_all_of_fixed_strip
