module

public import PrimeNumberTheoremAnd.StrongPNT
public import ThetaFromStrongPsi
public import SqrtTwoInputs
public import PrimeBandReduction

@[expose] public section

namespace Erdos385

/-- The strong prime number theorem discharges the Chebyshev input. The near-
square-root density-zero theorem now assumes only the middle-band estimate. -/
theorem erdos_385.variants.lb_almost_all_of_middle_band
    (hPS : Erdos430Sqrt.PrimeMiddleHyp) (ε : ℝ) (hε : 0 < ε) :
    {n : ℕ | (F n : ℝ) < n + (1 - ε) * √n}.HasDensity 0 :=
  erdos_385.variants.lb_almost_all_of_theta_and_middle_band
    (Erdos430Sqrt.thetaHyp_of_strongPsi StrongPNT) hPS ε hε

/-- The logarithmic-frequency portion is proved from StrongPNT. The only
remaining input is the higher part of the middle Fourier band. -/
theorem erdos_385.variants.lb_almost_all_of_high_band
    (hH : Erdos430Sqrt.PrimeHighBandHyp) (ε : ℝ) (hε : 0 < ε) :
    {n : ℕ | (F n : ℝ) < n + (1 - ε) * √n}.HasDensity 0 :=
  erdos_385.variants.lb_almost_all_of_theta_and_high_band
    (Erdos430Sqrt.thetaHyp_of_strongPsi StrongPNT) hH ε hε

/-- Near-square-root surplus for almost all integers, conditional only on
the exact higher-frequency normalized von Mangoldt prefix estimate. -/
theorem erdos_385.variants.lb_almost_all_of_mangoldt_high_band
    (hM : Erdos430Sqrt.MangoldtHighBandHyp) (ε : ℝ) (hε : 0 < ε) :
    {n : ℕ | (F n : ℝ) < n + (1 - ε) * √n}.HasDensity 0 :=
  erdos_385.variants.lb_almost_all_of_high_band
    (Erdos430Sqrt.primeHighBandHyp_of_mangoldt hM) ε hε

/-- The near-square-root density theorem needs only the Mangoldt prefixes
strictly above the seventh logarithmic power in the actual frequency variable. -/
theorem erdos_385.variants.lb_almost_all_of_upper_mangoldt
    (hM : Erdos430Sqrt.MangoldtBandOn (fun a t => Real.log a ^ 7 < |t|))
    (ε : ℝ) (hε : 0 < ε) :
    {n : ℕ | (F n : ℝ) < n + (1 - ε) * √n}.HasDensity 0 :=
  erdos_385.variants.lb_almost_all_of_high_band
    (Erdos430Sqrt.primeHighBandHyp_of_theta_and_upper_mangoldt
      (Erdos430Sqrt.thetaHyp_of_strongPsi StrongPNT) hM) ε hε

end Erdos385

/-- info: 'StrongPNT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms StrongPNT
/-- info: 'Erdos385.erdos_385.variants.lb_almost_all_of_middle_band' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Erdos385.erdos_385.variants.lb_almost_all_of_middle_band

/-- info: 'Erdos385.erdos_385.variants.lb_almost_all_of_high_band' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Erdos385.erdos_385.variants.lb_almost_all_of_high_band

/-- info: 'Erdos385.erdos_385.variants.lb_almost_all_of_mangoldt_high_band' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Erdos385.erdos_385.variants.lb_almost_all_of_mangoldt_high_band

/-- info: 'Erdos385.erdos_385.variants.lb_almost_all_of_upper_mangoldt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Erdos385.erdos_385.variants.lb_almost_all_of_upper_mangoldt
