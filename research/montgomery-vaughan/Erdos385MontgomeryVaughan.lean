module

public import Expdb.Fourier.L2Integral
import Mathlib.Tactic

@[expose] public section

open MeasureTheory
open scoped FourierTransform

namespace Erdos385

private theorem log_separation_of_le {a b N : ℕ} (ha : 0 < a) (hab : a < b)
    (hbN : b ≤ N) :
    1 / (N : ℝ) ≤ Real.log b - Real.log a := by
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hb' : (0 : ℝ) < b := by exact_mod_cast (ha.trans hab)
  have hN' : (0 : ℝ) < N := by exact_mod_cast (ha.trans (hab.trans_le hbN))
  have hNb : (b : ℝ) ≤ N := by exact_mod_cast hbN
  have hab' : (a : ℝ) + 1 ≤ b := by exact_mod_cast (show a + 1 ≤ b by omega)
  have hone : (1 : ℝ) ≤ (b : ℝ) - a := by linarith
  have hl := Real.log_le_sub_one_of_pos (div_pos ha' hb')
  rw [Real.log_div ha'.ne' hb'.ne'] at hl
  have ht : (b : ℝ) - a ≤ (Real.log b - Real.log a) * b := by
    have he : (a : ℝ) / b * b = a := div_mul_cancel₀ _ hb'.ne'
    nlinarith [mul_le_mul_of_nonneg_right hl hb'.le]
  have hlog : 0 ≤ Real.log b - Real.log a := by
    exact sub_nonneg.mpr (Real.log_le_log ha' (by exact_mod_cast hab.le))
  apply (div_le_iff₀ hN').mpr
  nlinarith [mul_le_mul_of_nonneg_left hNb hlog]

private theorem logFrequency_separated (N : ℕ) (hN : 0 < N) :
    Expdb.IsSeparatedFamily (1 / (2 * Real.pi * (N : ℝ)))
      (fun n : ↥(Finset.Icc 1 N) => -(Real.log (n : ℕ)) / (2 * Real.pi)) := by
  intro i j hij
  have hp : 0 < 2 * Real.pi := by positivity
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hv : (i : ℕ) ≠ (j : ℕ) := fun h => hij (Subtype.ext h)
  have hi := Finset.mem_Icc.mp i.property
  have hj := Finset.mem_Icc.mp j.property
  rw [Real.dist_eq, ← sub_div, abs_div, abs_of_pos hp]
  apply (le_div_iff₀ hp).mpr
  have heq : 1 / (2 * Real.pi * (N : ℝ)) * (2 * Real.pi) = 1 / (N : ℝ) := by
    field_simp
  rw [heq]
  rw [show -Real.log (i : ℕ) - -Real.log (j : ℕ) =
    Real.log (j : ℕ) - Real.log (i : ℕ) by ring]
  rcases lt_or_gt_of_ne hv with h | h
  · exact (log_separation_of_le (by omega : 0 < (i : ℕ)) h hj.2).trans (le_abs_self _)
  · have hs := log_separation_of_le (by omega : 0 < (j : ℕ)) h hi.2
    have he : Real.log (i : ℕ) - Real.log (j : ℕ) =
        -(Real.log (j : ℕ) - Real.log (i : ℕ)) := by ring
    exact hs.trans (he.symm ▸ neg_le_abs _)

private theorem fourier_logFrequency (n : ℕ) (t : ℝ) :
    (𝐞 (-(Real.log n) / (2 * Real.pi) * t) : ℂ) =
      Complex.exp (-(((t * Real.log n : ℝ) : ℂ) * Complex.I)) := by
  rw [Real.fourierChar_apply]
  congr 1
  rw [← neg_mul, ← Complex.ofReal_neg]
  congr 1
  field_simp

/-- Montgomery–Vaughan bound in the exact form used by the square-root
almost-all formalization, specializing Expdb's separated-frequency estimate. -/
theorem montgomeryVaughan :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) (b : ℕ → ℂ) (T : ℝ), 0 ≤ T →
      ∫ t in -T..T, ‖∑ n ∈ Finset.Icc 1 N,
          b n * Complex.exp (-(((t * Real.log n : ℝ) : ℂ) * Complex.I))‖ ^ 2 ≤
        (2 * T + C * N) * ∑ n ∈ Finset.Icc 1 N, ‖b n‖ ^ 2 := by
  obtain ⟨C, hC, hMV⟩ := Expdb.l2_integral_estimate
  refine ⟨C * (2 * Real.pi), by positivity, ?_⟩
  intro N b T hT
  rcases N.eq_zero_or_pos with rfl | hN
  · simp
  let a : ↥(Finset.Icc 1 N) → ℂ := fun n => b n
  let ξ : ↥(Finset.Icc 1 N) → ℝ := fun n => -(Real.log (n : ℕ)) / (2 * Real.pi)
  let R : ℝ := 2 * Real.pi * N
  have hR : 0 < R := by dsimp [R]; positivity
  have hsep : Expdb.IsSeparatedFamily (1 / R) ξ := logFrequency_separated N hN
  have hInterval : -T ≤ T := by linarith
  obtain ⟨θ, hθ, hEq⟩ := hMV a ξ R hR hsep (-T) T (2 * T) (by ring) hInterval
  have hθ' : θ ≤ C := (le_abs_self _).trans hθ
  have hcoeff : 2 * T + θ * R ≤ 2 * T + (C * (2 * Real.pi)) * N := by
    have hh := mul_le_mul_of_nonneg_right hθ' hR.le
    dsimp [R] at hh
    linarith
  have hsum : ∀ t : ℝ, (∑ n : ↥(Finset.Icc 1 N), a n * (𝐞 (ξ n * t) : ℂ)) =
      ∑ n ∈ Finset.Icc 1 N,
          b n * Complex.exp (-(((t * Real.log n : ℝ) : ℂ) * Complex.I)) := by
    intro t
    simp only [a, ξ, fourier_logFrequency]
    exact (Finset.sum_subtype (Finset.Icc 1 N) (fun _ => Iff.rfl)
      (fun n : ℕ => b n * Complex.exp (-(((t * Real.log n : ℝ) : ℂ) * Complex.I)))).symm
  have hmass : ∑ n : ↥(Finset.Icc 1 N), ‖a n‖ ^ 2 =
      ∑ n ∈ Finset.Icc 1 N, ‖b n‖ ^ 2 :=
    (Finset.sum_subtype (Finset.Icc 1 N) (fun _ => Iff.rfl) (fun n : ℕ => ‖b n‖ ^ 2)).symm
  rw [intervalIntegral.integral_of_le hInterval, ← integral_Icc_eq_integral_Ioc]
  simp_rw [← hsum]
  rw [hEq, ← hmass]
  exact mul_le_mul_of_nonneg_right hcoeff (Finset.sum_nonneg fun _ _ => sq_nonneg _)

end Erdos385

#print axioms Expdb.l2_integral_estimate
#print axioms Erdos385.montgomeryVaughan
