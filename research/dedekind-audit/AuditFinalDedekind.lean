module

public import DedekindZetaZeroFree.Main
public import RatContinuationAudit
public import SqrtFixedStrip
public import Mathlib.Tactic.Linarith

public section

theorem Erdos385.erdos_385.variants.lb_almost_all_unconditional
    (ε : ℝ) (hε : 0 < ε) :
    {n : ℕ | (Erdos385.F n : ℝ) < n + (1 - ε) * √n}.HasDensity 0 := by
  apply Erdos385.erdos_385.variants.lb_almost_all_of_fixed_strip _ ε hε
  refine ⟨1, ?_⟩
  intro z hz hRe
  have hzim : z.im ≠ 0 := by
    intro h
    have hbad : (1 : ℝ) ≤ 0 := by simpa only [h, abs_zero] using hz
    exact (not_le_of_gt zero_lt_one) hbad
  have hz1 : z ≠ 1 := by intro h; exact hzim (by simp [h])
  obtain ⟨f, hf, hEq, hNZ⟩ := DedekindZetaZeroFree.dedekindZeta_ne_zero ℚ
  rw [← ratContinuation_eq hf hEq hzim]
  exact hNZ z (by linarith) hz1

/-- info: 'DedekindZetaZeroFree.dedekindZeta_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms DedekindZetaZeroFree.dedekindZeta_ne_zero

/-- info: 'Erdos385.erdos_385.variants.lb_almost_all_unconditional' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos385.erdos_385.variants.lb_almost_all_unconditional
