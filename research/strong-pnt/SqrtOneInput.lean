module

public import PrimeNumberTheoremAnd.StrongPNT
public import ThetaFromStrongPsi
public import SqrtTwoInputs

@[expose] public section

namespace Erdos385

/-- The strong prime number theorem discharges the Chebyshev input. The near-
square-root density-zero theorem now assumes only the middle-band estimate. -/
theorem erdos_385.variants.lb_almost_all_of_middle_band
    (hPS : Erdos430Sqrt.PrimeMiddleHyp) (ε : ℝ) (hε : 0 < ε) :
    {n : ℕ | (F n : ℝ) < n + (1 - ε) * √n}.HasDensity 0 :=
  erdos_385.variants.lb_almost_all_of_theta_and_middle_band
    (Erdos430Sqrt.thetaHyp_of_strongPsi StrongPNT) hPS ε hε

end Erdos385

/-- info: 'StrongPNT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms StrongPNT
/-- info: 'Erdos385.erdos_385.variants.lb_almost_all_of_middle_band' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Erdos385.erdos_385.variants.lb_almost_all_of_middle_band
