module

public import PrimeAbel
public import SqrtTwoInputs

/-!
# The exact lower band and the remaining higher band

The lower-band estimate follows from the power-of-log Chebyshev estimate,
using Abel summation on the exact integer interval of the Erdős polynomial.
Only the higher portion of the middle Fourier band needs a separate bound.
-/

@[expose] public section

open Complex Filter Finset
open scoped Topology

noncomputable section

namespace Erdos430Sqrt

/-- The remaining estimate, on the part of the middle Fourier band above
the sixth power of the logarithm. -/
def PrimeHighBandHyp : Prop :=
  ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ C : ℝ, 0 ≤ C ∧
    ∀ᶠ Y : ℝ in atTop, ∀ w : ℝ,
      Real.log Y ^ 6 < |w| → |w| ≤ Real.log Y ^ 2 / θs ε Y →
        ‖polyW (primesP ε Y) w‖ ≤ C / Real.log Y ^ 4

/-- The direct Abel bound up to the cutoff in the actual frequency variable. -/
theorem prime_below_cutoff_of_theta (hθ : ThetaHyp) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ Y : ℝ in atTop, ∀ w : ℝ,
      Real.log Y ^ 3 ≤ |w| →
      |2 * Real.pi * w| ≤ Real.log (↑(⌈P₁ ε Y⌉₊ - 1 : ℕ)) ^ 7 →
        ‖polyW (primesP ε Y) w‖ ≤ C / Real.log Y ^ 4 := by
  obtain ⟨C, hC, hθ⟩ := hθ
  refine ⟨4 ^ 4 * (2 + 2 + (2 + 3 * 2) * C * 2), by positivity, ?_⟩
  have hlargeLog : ∀ᶠ Y : ℝ in atTop, (4 : ℝ) ≤ Real.log Y :=
    (tendsto_atTop.1 Real.tendsto_log_atTop) _
  filter_upwards [eventually_ge_atTop (16 : ℝ), hlargeLog] with Y hY hlarge
  intro w hwlo hwhi
  let n : ℕ := ⌈P₁ ε Y⌉₊
  let a : ℝ := (n - 1 : ℕ)
  let b : ℝ := P₂ ε Y
  let t : ℝ := 2 * Real.pi * w
  have hY0 : 0 < Y := by linarith
  have hs4 := sqrtY_ge hε hε1 hY
  have hs2 := Real.sq_sqrt hY0.le
  have hp₁ := P₁_ge hε hε1 hY
  have hncast : P₁ ε Y ≤ (n : ℝ) := Nat.le_ceil _
  have hn0 : 0 < n := by
    have hp : 0 < P₁ ε Y := by linarith
    exact_mod_cast hp.trans_le hncast
  have hnEq : (n : ℝ) = a + 1 := by
    have hn' : n - 1 + 1 = n := by omega
    change (n : ℝ) = ((n - 1 : ℕ) : ℝ) + 1
    exact_mod_cast hn'.symm
  have haP : a ≤ P₁ ε Y := by
    by_contra! h
    have hh : n ≤ n - 1 := Nat.ceil_le.mpr h.le
    omega
  have haS : √Y / 2 ≤ a := by linarith
  have ha2 : 2 ≤ a := by linarith
  have ha : 1 < a := by linarith
  have ha0 : 0 < a := by linarith
  have hab : a ≤ b := haP.trans (P₁_le_P₂ hε hε1 hY)
  have hbS : b ≤ √Y := P₂_le hε hε1 hY
  have hb2 : b ≤ 2 * a := by linarith
  have hSle : √Y ≤ Y := by
    have hmul := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ √Y by linarith)
      (Real.sqrt_nonneg Y)
    nlinarith
  have hLupper : Real.log a ≤ Real.log Y :=
    Real.log_le_log ha0 (hab.trans (hbS.trans hSle))
  have hLlower : Real.log Y ≤ 4 * Real.log a := by
    have hsq : √Y ≤ a ^ 2 := by
      have hm := mul_le_mul_of_nonneg_right ha2 ha0.le
      nlinarith
    have hsq' := pow_le_pow_left₀ (Real.sqrt_nonneg Y) hsq 2
    have ha4 : Y ≤ a ^ 4 := by nlinarith
    simpa only [Real.log_pow, Nat.cast_ofNat] using Real.log_le_log hY0 ha4
  have hLA1 : 1 ≤ Real.log a := by linarith
  have hLY0 : 0 ≤ Real.log Y := (logY_ge hε hε1 hY).trans' (by norm_num)
  have htEq : |t| = 2 * Real.pi * |w| := by
    simp only [t, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2),
      abs_of_pos Real.pi_pos, mul_assoc]
  have htlo : Real.log a ^ 3 ≤ |t| := by
    rw [htEq]
    exact (pow_le_pow_left₀ (by positivity) hLupper _).trans
      (hwlo.trans (by nlinarith [Real.pi_gt_three, abs_nonneg w]))
  have hthi : |t| ≤ Real.log a ^ 7 := hwhi
  have hterms (x : ℝ) (hx : x ∈ Set.Icc a b) :
      |Chebyshev.theta x - x| ≤ C * x / Real.log x ^ (7 + 3) :=
    hθ x (ha2.trans hx.1)
  have h := PrimeAbel.norm_prime_sum_le_on_log_band 7 ha hab
    (show (0 : ℝ) ≤ 2 by norm_num) hb2 hC hLA1 htlo hthi hterms
  have hfin : Finset.Ioc ⌊a⌋₊ ⌊b⌋₊ = Finset.Icc n ⌊b⌋₊ := by
    ext p
    change (p ∈ Finset.Ioc ⌊((n - 1 : ℕ) : ℝ)⌋₊ ⌊b⌋₊) ↔ _
    rw [Nat.floor_natCast]
    simp only [Finset.mem_Ioc, Finset.mem_Icc]
    omega
  have hpoly : polyW (primesP ε Y) w =
      ∑ p ∈ (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, PrimeAbel.phase t p / (p : ℂ) := by
    rw [polyW_primesP_eq hε hε1 hY, hfin]
    apply Finset.sum_congr rfl
    intro p _
    rw [PrimeAbel.phase, div_eq_mul_inv, mul_comm (Complex.exp _) _]
    congr 2
    unfold t
    push_cast
    ring
  rw [hpoly]
  refine h.trans ?_
  have hlogPos : 0 < Real.log Y := Real.log_pos (by linarith)
  calc
    _ ≤ (2 + 2 + (2 + 3 * 2) * C * 2) / (Real.log Y / 4) ^ 4 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_left₀ (by positivity) (by linarith : Real.log Y / 4 ≤ Real.log a) 4)
    _ = _ := by field_simp

/-- Chebyshev's log-power bound alone supplies the exact lower band in
the Erdős polynomial, with no endpoint correction. -/
theorem prime_lower_band_of_theta (hθ : ThetaHyp) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ Y : ℝ in atTop, ∀ w : ℝ,
      Real.log Y ^ 3 ≤ |w| → |w| ≤ Real.log Y ^ 6 →
        ‖polyW (primesP ε Y) w‖ ≤ C / Real.log Y ^ 4 := by
  obtain ⟨C, hC, hCut⟩ := prime_below_cutoff_of_theta hθ hε hε1
  refine ⟨C, hC, ?_⟩
  have hlargeLog : ∀ᶠ Y : ℝ in atTop, 8 * (4 : ℝ) ^ 7 ≤ Real.log Y :=
    (tendsto_atTop.1 Real.tendsto_log_atTop) _
  filter_upwards [hCut, eventually_ge_atTop (16 : ℝ), hlargeLog] with Y hCut hY hlarge
  intro w hwlo hwhi
  let n : ℕ := ⌈P₁ ε Y⌉₊
  let a : ℝ := (n - 1 : ℕ)
  let t : ℝ := 2 * Real.pi * w
  have hY0 : 0 < Y := by linarith
  have hs4 := sqrtY_ge hε hε1 hY
  have hs2 := Real.sq_sqrt hY0.le
  have hp₁ := P₁_ge hε hε1 hY
  have hncast : P₁ ε Y ≤ (n : ℝ) := Nat.le_ceil _
  have hn0 : 0 < n := by
    have hp : 0 < P₁ ε Y := by linarith
    exact_mod_cast hp.trans_le hncast
  have hnEq : (n : ℝ) = a + 1 := by
    have hn' : n - 1 + 1 = n := by omega
    change (n : ℝ) = ((n - 1 : ℕ) : ℝ) + 1
    exact_mod_cast hn'.symm
  have haP : a ≤ P₁ ε Y := by
    by_contra! h
    have hh : n ≤ n - 1 := Nat.ceil_le.mpr h.le
    omega
  have haS : √Y / 2 ≤ a := by linarith
  have ha2 : 2 ≤ a := by linarith
  have ha0 : 0 < a := by linarith
  have hLlower : Real.log Y ≤ 4 * Real.log a := by
    have hsq : √Y ≤ a ^ 2 := by
      have hm := mul_le_mul_of_nonneg_right ha2 ha0.le
      nlinarith
    have hsq' := pow_le_pow_left₀ (Real.sqrt_nonneg Y) hsq 2
    have ha4 : Y ≤ a ^ 4 := by nlinarith
    simpa only [Real.log_pow, Nat.cast_ofNat] using Real.log_le_log hY0 ha4
  have hLY0 : 0 ≤ Real.log Y := (logY_ge hε hε1 hY).trans' (by norm_num)
  have htEq : |t| = 2 * Real.pi * |w| := by
    simp only [t, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2),
      abs_of_pos Real.pi_pos, mul_assoc]
  have hthi : |t| ≤ Real.log a ^ 7 := by
    rw [htEq]
    have hLA : 8 * (4 : ℝ) ^ 6 ≤ Real.log a := by nlinarith
    calc
      _ ≤ 8 * Real.log Y ^ 6 := by
        exact mul_le_mul (by linarith [Real.pi_lt_four]) hwhi (abs_nonneg _) (by norm_num)
      _ ≤ 8 * (4 * Real.log a) ^ 6 := by
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hLY0 hLlower _) (by norm_num)
      _ = (8 * (4 : ℝ) ^ 6) * Real.log a ^ 6 := by ring
      _ ≤ Real.log a * Real.log a ^ 6 :=
        mul_le_mul_of_nonneg_right hLA (by positivity)
      _ = _ := by ring
  exact hCut w hwlo hthi

/-- Normalized high-frequency von Mangoldt prefixes over the exact
half-open intervals coming from the Erdős prime polynomial. -/
def MangoldtHighBandHyp : Prop :=
  ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ C : ℝ, 0 ≤ C ∧
    ∀ᶠ Y : ℝ in atTop, ∀ w : ℝ,
      Real.log Y ^ 6 < |w| → |w| ≤ Real.log Y ^ 2 / θs ε Y →
      ∀ x ∈ Set.Icc ((⌈P₁ ε Y⌉₊ - 1 : ℕ) : ℝ) (P₂ ε Y),
        ‖PrimeAbel.mangoldtPrefix (2 * Real.pi * w) (↑(⌈P₁ ε Y⌉₊ - 1 : ℕ)) x‖ ≤
          C / Real.log (↑(⌈P₁ ε Y⌉₊ - 1 : ℕ)) ^ 3

/-- Restrict the needed Mangoldt prefixes by a condition on the left endpoint and frequency. -/
def MangoldtBandOn (usePrefix : ℝ → ℝ → Prop) : Prop :=
  ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ C : ℝ, 0 ≤ C ∧
    ∀ᶠ Y : ℝ in atTop, ∀ w : ℝ,
      Real.log Y ^ 6 < |w| → |w| ≤ Real.log Y ^ 2 / θs ε Y →
      usePrefix (↑(⌈P₁ ε Y⌉₊ - 1 : ℕ)) (2 * Real.pi * w) →
      ∀ x ∈ Set.Icc ((⌈P₁ ε Y⌉₊ - 1 : ℕ) : ℝ) (P₂ ε Y),
        ‖PrimeAbel.mangoldtPrefix (2 * Real.pi * w) (↑(⌈P₁ ε Y⌉₊ - 1 : ℕ)) x‖ ≤
          C / Real.log (↑(⌈P₁ ε Y⌉₊ - 1 : ℕ)) ^ 3

/-- Reduce the remaining higher-band input to a log-cubed estimate
for normalized Mangoldt prefixes. -/
theorem prime_high_band_on_of_mangoldt {usePrefix : ℝ → ℝ → Prop}
    (hM : MangoldtBandOn usePrefix) :
    ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ C : ℝ, 0 ≤ C ∧
      ∀ᶠ Y : ℝ in atTop, ∀ w : ℝ,
      Real.log Y ^ 6 < |w| → |w| ≤ Real.log Y ^ 2 / θs ε Y →
      usePrefix (↑(⌈P₁ ε Y⌉₊ - 1 : ℕ)) (2 * Real.pi * w) →
      ‖polyW (primesP ε Y) w‖ ≤ C / Real.log Y ^ 4 := by
  intro ε hε hε1
  obtain ⟨C, hC, hM⟩ := hM ε hε hε1
  obtain ⟨D, hD, hA⟩ := PrimeAbel.eventually_norm_prime_sum_le_of_mangoldt_prefix
  obtain ⟨a₀, ha₀⟩ := eventually_atTop.1 hA
  let B := max a₀ 0
  have hB : 0 ≤ B := le_max_right _ _
  refine ⟨4 ^ 4 * (2 * (C + D)), by positivity, ?_⟩
  filter_upwards [hM, eventually_ge_atTop (16 : ℝ), eventually_ge_atTop ((2 * B) ^ 2)]
    with Y hM hY hYB
  intro w hwlo hwhi huse
  let n : ℕ := ⌈P₁ ε Y⌉₊
  let a : ℝ := (n - 1 : ℕ)
  let b : ℝ := P₂ ε Y
  let t : ℝ := 2 * Real.pi * w
  have hY0 : 0 < Y := by linarith
  have hs4 := sqrtY_ge hε hε1 hY
  have hs2 := Real.sq_sqrt hY0.le
  have hp₁ := P₁_ge hε hε1 hY
  have hncast : P₁ ε Y ≤ (n : ℝ) := Nat.le_ceil _
  have hn0 : 0 < n := by
    have hp : 0 < P₁ ε Y := by linarith
    exact_mod_cast hp.trans_le hncast
  have hnEq : (n : ℝ) = a + 1 := by
    have hn' : n - 1 + 1 = n := by omega
    change (n : ℝ) = ((n - 1 : ℕ) : ℝ) + 1
    exact_mod_cast hn'.symm
  have haP : a ≤ P₁ ε Y := by
    by_contra! h
    have hh : n ≤ n - 1 := Nat.ceil_le.mpr h.le
    omega
  have haS : √Y / 2 ≤ a := by linarith
  have ha2 : 2 ≤ a := by linarith
  have ha0 : 0 < a := by linarith
  have hab : a ≤ b := haP.trans (P₁_le_P₂ hε hε1 hY)
  have hbS : b ≤ √Y := P₂_le hε hε1 hY
  have hb2 : b ≤ 2 * a := by linarith
  have hLlower : Real.log Y ≤ 4 * Real.log a := by
    have hsq : √Y ≤ a ^ 2 := by
      have hm := mul_le_mul_of_nonneg_right ha2 ha0.le
      nlinarith
    have hsq' := pow_le_pow_left₀ (Real.sqrt_nonneg Y) hsq 2
    have ha4 : Y ≤ a ^ 4 := by nlinarith
    simpa only [Real.log_pow, Nat.cast_ofNat] using Real.log_le_log hY0 ha4
  have hLY0 : 0 ≤ Real.log Y := (logY_ge hε hε1 hY).trans' (by norm_num)
  have hfin : Finset.Ioc ⌊a⌋₊ ⌊b⌋₊ = Finset.Icc n ⌊b⌋₊ := by
    ext p
    change (p ∈ Finset.Ioc ⌊((n - 1 : ℕ) : ℝ)⌋₊ ⌊b⌋₊) ↔ _
    rw [Nat.floor_natCast]
    simp only [Finset.mem_Ioc, Finset.mem_Icc]
    omega
  have hpoly : polyW (primesP ε Y) w =
      ∑ p ∈ (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, PrimeAbel.phase t p / (p : ℂ) := by
    rw [polyW_primesP_eq hε hε1 hY, hfin]
    apply Finset.sum_congr rfl
    intro p _
    rw [PrimeAbel.phase, div_eq_mul_inv, mul_comm (Complex.exp _) _]
    congr 2
    unfold t
    push_cast
    ring
  have hBs : 2 * B ≤ √Y := by
    calc
      _ = √((2 * B) ^ 2) := (Real.sqrt_sq (by positivity)).symm
      _ ≤ _ := Real.sqrt_le_sqrt hYB
  have haB : a₀ ≤ a := (le_max_left _ _).trans (by linarith)
  have h := ha₀ a haB b t C hab hb2 hC (hM w hwlo hwhi huse)
  rw [hpoly]
  refine h.trans ?_
  have hlogPos : 0 < Real.log Y := Real.log_pos (by linarith)
  calc
    _ ≤ (2 * (C + D)) / (Real.log Y / 4) ^ 4 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_left₀ (by positivity) (by linarith : Real.log Y / 4 ≤ Real.log a) 4)
    _ = _ := by field_simp

/-- The original unrestricted Mangoldt reduction. -/
theorem primeHighBandHyp_of_mangoldt (hM : MangoldtHighBandHyp) : PrimeHighBandHyp := by
  have h : MangoldtBandOn (fun _ _ => True) := by
    intro ε hε hε1
    obtain ⟨C, hC, h⟩ := hM ε hε hε1
    exact ⟨C, hC, h.mono fun _ h w hw₁ hw₂ _ => h w hw₁ hw₂⟩
  intro ε hε hε1
  obtain ⟨C, hC, h⟩ := prime_high_band_on_of_mangoldt h ε hε hε1
  exact ⟨C, hC, h.mono fun _ h w hw₁ hw₂ => h w hw₁ hw₂ trivial⟩

/-- Only frequencies above the seventh logarithmic power of the left endpoint
need a Mangoldt prefix estimate. The frequencies below it use direct Abel summation. -/
theorem primeHighBandHyp_of_theta_and_upper_mangoldt (hθ : ThetaHyp)
    (hM : MangoldtBandOn (fun a t => Real.log a ^ 7 < |t|)) : PrimeHighBandHyp := by
  intro ε hε hε1
  obtain ⟨CA, hCA, hA⟩ := prime_below_cutoff_of_theta hθ hε hε1
  obtain ⟨CM, hCM, hM⟩ := prime_high_band_on_of_mangoldt hM ε hε hε1
  refine ⟨CA + CM, add_nonneg hCA hCM, ?_⟩
  filter_upwards [hA, hM, eventually_ge_atTop (16 : ℝ)] with Y hA hM hY
  have hL := logY_ge hε hε1 hY
  intro w hlo hhi
  by_cases hcut : |2 * Real.pi * w| ≤ Real.log (↑(⌈P₁ ε Y⌉₊ - 1 : ℕ)) ^ 7
  · have hpow : Real.log Y ^ 3 ≤ Real.log Y ^ 6 := by
      calc
        _ = Real.log Y ^ 3 * 1 := (mul_one _).symm
        _ ≤ Real.log Y ^ 3 * Real.log Y ^ 3 :=
          mul_le_mul_of_nonneg_left (one_le_pow₀ hL) (by positivity)
        _ = _ := by ring
    exact (hA w (hpow.trans hlo.le) hcut).trans
      (div_le_div_of_nonneg_right (by linarith) (by positivity))
  · exact (hM w hlo hhi (lt_of_not_ge hcut)).trans
      (div_le_div_of_nonneg_right (by linarith) (by positivity))

/-- Combining the checked lower band with the named higher-band input
gives the precise estimate used by the mean-square argument. -/
theorem primeMiddleHyp_of_theta_and_high (hθ : ThetaHyp) (hH : PrimeHighBandHyp) :
    PrimeMiddleHyp := by
  intro ε hε hε1
  obtain ⟨CL, hCL, hL⟩ := prime_lower_band_of_theta hθ hε hε1
  obtain ⟨CH, hCH, hH⟩ := hH ε hε hε1
  refine ⟨CL + CH, ?_⟩
  filter_upwards [hL, hH, eventually_ge_atTop (16 : ℝ)] with Y hl hh hY
  have hlog : 0 < Real.log Y := zero_lt_one.trans_le (logY_ge hε hε1 hY)
  intro w hwlo hwhi
  have hnonneg : 0 ≤ CL + CH := add_nonneg hCL hCH
  by_cases hw : |w| ≤ Real.log Y ^ 6
  · exact (hl w hwlo hw).trans (by
      rw [abs_of_nonneg hnonneg]
      exact div_le_div_of_nonneg_right (by linarith) (by positivity))
  · exact (hh w (lt_of_not_ge hw) hwhi).trans (by
      rw [abs_of_nonneg hnonneg]
      exact div_le_div_of_nonneg_right (by linarith) (by positivity))

end Erdos430Sqrt

namespace Erdos385

/-- With the two classical inputs discharged as in the strong-PNT build,
only the higher frequency estimate remains. This formulation leaves the
Chebyshev input explicit so that the reduction can be built without the strong-PNT checkout. -/
theorem erdos_385.variants.lb_almost_all_of_theta_and_high_band
    (hθ : Erdos430Sqrt.ThetaHyp) (hH : Erdos430Sqrt.PrimeHighBandHyp)
    (ε : ℝ) (hε : 0 < ε) :
    {n : ℕ | (F n : ℝ) < n + (1 - ε) * √n}.HasDensity 0 :=
  erdos_385.variants.lb_almost_all_of_theta_and_middle_band hθ
    (Erdos430Sqrt.primeMiddleHyp_of_theta_and_high hθ hH) ε hε

end Erdos385

#print axioms Erdos430Sqrt.prime_lower_band_of_theta
#print axioms Erdos430Sqrt.primeMiddleHyp_of_theta_and_high
#print axioms Erdos385.erdos_385.variants.lb_almost_all_of_theta_and_high_band

#print axioms Erdos430Sqrt.primeHighBandHyp_of_mangoldt

/-- info: 'Erdos430Sqrt.primeHighBandHyp_of_theta_and_upper_mangoldt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Erdos430Sqrt.primeHighBandHyp_of_theta_and_upper_mangoldt
