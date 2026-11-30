module

public import Erdos430Sqrt.Hypotheses

@[expose] public section

open Filter Asymptotics
open scoped Topology

namespace Erdos430Sqrt

/-- The quantitative Chebyshev psi estimate furnished by a strong PNT. -/
def StrongPsiEstimate : Prop :=
  ∃ c > 0, (Chebyshev.psi - id) =O[atTop]
    fun (x : ℝ) ↦ x * Real.exp (-c * (Real.log x) ^ ((1 : ℝ) / 2))

/-- The strong psi remainder gives Chebyshev theta with any fixed power of log
saving; the estimate holds for all real x ≥ 2 after enlarging its constant. -/
theorem theta_log_power_of_strongPsi (h : StrongPsiEstimate) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 2 ≤ x →
      |Chebyshev.theta x - x| ≤ C * x / Real.log x ^ k := by
  obtain ⟨c, hc, hp⟩ := h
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
  have hlog : ∀ᶠ x : ℝ in atTop, Real.log x ^ (k + 1) ≤ √x := by
    have hl := (isLittleO_log_rpow_rpow_atTop ((k + 1 : ℕ) : ℝ)
      (by norm_num : (0 : ℝ) < 1 / 2)).bound one_pos
    filter_upwards [hl, eventually_ge_atTop (1 : ℝ)] with x hh hx
    change ‖Real.log x ^ ((↑(k + 1 : ℕ) : ℝ))‖ ≤ 1 * ‖x ^ ((1 : ℝ) / 2)‖ at hh
    simpa only [Real.rpow_natCast, ← Real.sqrt_eq_rpow, Real.norm_eq_abs, one_mul,
      abs_of_nonneg (pow_nonneg (Real.log_nonneg hx) (k + 1)),
      abs_of_nonneg (Real.sqrt_nonneg x)] using hh
  have hev : ∀ᶠ x : ℝ in atTop,
      |Chebyshev.theta x - x| ≤ (|Cp| + 2) * x / Real.log x ^ k := by
    filter_upwards [hCp, hexp, hlog, eventually_ge_atTop (2 : ℝ)] with x hx hE hL hx2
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
    have htheta := Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log (x := x) (by linarith)
    have hsq := Real.sq_sqrt hx0.le
    have hL' := mul_le_mul_of_nonneg_left hL (show 0 ≤ √x by positivity)
    rw [pow_succ] at hL'
    have hr1 : |Chebyshev.psi x - x| * Real.log x ^ k ≤ |Cp| * x := by
      calc
        _ ≤ (|Cp| * (x * Real.exp (-c * √(Real.log x)))) * Real.log x ^ k :=
          mul_le_mul_of_nonneg_right hpsi hk0.le
        _ = (|Cp| * x) * (Real.log x ^ k * Real.exp (-c * √(Real.log x))) := by ring
        _ ≤ _ := by simpa using mul_le_mul_of_nonneg_left hE (by positivity : 0 ≤ |Cp| * x)
    have hr2 : |Chebyshev.psi x - Chebyshev.theta x| * Real.log x ^ k ≤ 2 * x := by
      have h := mul_le_mul_of_nonneg_right htheta hk0.le
      nlinarith only [h, hL', hsq]
    apply (le_div_iff₀ hk0).2
    have habs : |Chebyshev.theta x - x| ≤
        |Chebyshev.psi x - x| + |Chebyshev.psi x - Chebyshev.theta x| := by
      convert abs_sub_le (Chebyshev.theta x) (Chebyshev.psi x) x using 1
      rw [abs_sub_comm (Chebyshev.theta x), add_comm]
    calc
      _ ≤ (|Chebyshev.psi x - x| + |Chebyshev.psi x - Chebyshev.theta x|) *
          Real.log x ^ k := mul_le_mul_of_nonneg_right habs hk0.le
      _ ≤ _ := by rw [add_mul, add_mul]; exact add_le_add hr1 hr2
  obtain ⟨X, hX⟩ := eventually_atTop.mp hev
  set B := max X 2
  have hB : 2 ≤ B := le_max_right _ _
  refine ⟨max (|Cp| + 2) ((Real.log 4 + 1) * Real.log B ^ k),
    (by positivity : 0 ≤ |Cp| + 2).trans (le_max_left _ _), ?_⟩
  intro x hx
  have hx0 : 0 < x := by linarith
  have hl0 := Real.log_pos (show 1 < x by linarith)
  have hk0 : 0 < Real.log x ^ k := by positivity
  by_cases hbx : B ≤ x
  · exact (hX x ((le_max_left _ _).trans hbx)).trans
      (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hx0.le) hk0.le)
  · have hth0 := Chebyshev.theta_nonneg x
    have hth := Chebyshev.theta_le_log4_mul_x hx0.le
    have habs : |Chebyshev.theta x - x| ≤ (Real.log 4 + 1) * x := by
      have hh := abs_sub (Chebyshev.theta x) x
      rw [abs_of_nonneg hth0, abs_of_pos hx0] at hh
      linarith
    have hpow := pow_le_pow_left₀ hl0.le
      (Real.log_le_log hx0 (le_of_not_ge hbx)) k
    apply (le_div_iff₀ hk0).2
    calc
      _ ≤ ((Real.log 4 + 1) * x) * Real.log x ^ k :=
        mul_le_mul_of_nonneg_right habs hk0.le
      _ ≤ ((Real.log 4 + 1) * x) * Real.log B ^ k :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = ((Real.log 4 + 1) * Real.log B ^ k) * x := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hx0.le

theorem thetaHyp_of_strongPsi (h : StrongPsiEstimate) : ThetaHyp :=
  theta_log_power_of_strongPsi h 10

end Erdos430Sqrt

#print axioms Erdos430Sqrt.theta_log_power_of_strongPsi
#print axioms Erdos430Sqrt.thetaHyp_of_strongPsi
