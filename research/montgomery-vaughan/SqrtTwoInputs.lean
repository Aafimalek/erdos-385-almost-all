module

public import Erdos385MontgomeryVaughan
public import Palomar.SqrtAlmostAll.Solution

@[expose] public section

namespace Erdos385

/-- The square-root-scale almost-all lower bound with the Montgomery–Vaughan
input discharged. The Chebyshev and short prime-sum estimates are still hypotheses. -/
theorem erdos_385.variants.lb_almost_all_of_theta_and_prime_sums
    (hθ : Erdos430Sqrt.ThetaHyp) (hPS : Erdos430Sqrt.PrimeSumHyp)
    (ε : ℝ) (hε : 0 < ε) :
    {n : ℕ | (F n : ℝ) < n + (1 - ε) * √n}.HasDensity 0 :=
  erdos_385.variants.lb_almost_all_of_classical montgomeryVaughan hθ hPS ε hε

/-- The same density-zero theorem needs only the exact middle Fourier band,
and the bound's constants may depend on the requested surplus parameter. -/
theorem erdos_385.variants.lb_almost_all_of_theta_and_middle_band
    (hθ : Erdos430Sqrt.ThetaHyp) (hPS : Erdos430Sqrt.PrimeMiddleHyp)
    (ε : ℝ) (hε : 0 < ε) :
    {n : ℕ | (F n : ℝ) < n + (1 - ε) * √n}.HasDensity 0 := by
  unfold Set.HasDensity
  refine (Erdos430Sqrt.sqrt_almost_all_of_middle montgomeryVaughan hθ hPS hε).congr
    (fun b => ?_)
  rw [partialDensity_eq]
  simp only [Erdos430Sqrt.badBelow, Set.mem_ofPred_eq, F_eq]

end Erdos385

#print axioms Erdos385.erdos_385.variants.lb_almost_all_of_theta_and_prime_sums

#print axioms Erdos385.erdos_385.variants.lb_almost_all_of_theta_and_middle_band
