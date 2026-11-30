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

end Erdos385

#print axioms Erdos385.erdos_385.variants.lb_almost_all_of_theta_and_prime_sums
