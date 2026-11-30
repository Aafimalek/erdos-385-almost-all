module

public import Erdos430Density

@[expose] public section

open Finset Filter Topology

namespace Erdos430

private theorem primeCounting_div_le_inv_log {X : ℕ} (hX : 2 ≤ X) :
    (Nat.primeCounting X : ℝ) / X ≤ (2 * Real.log 4 + 2) / Real.log X := by
  have hXpos : (0 : ℝ) < X := by exact_mod_cast (by omega : 0 < X)
  have hl : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have hsq : 0 < √(X : ℝ) := Real.sqrt_pos.mpr hXpos
  have hlogsqrt : Real.log (X : ℝ) ≤ 2 * √(X : ℝ) := by
    have h := Real.log_le_sub_one_of_pos hsq
    rw [Real.log_sqrt hXpos.le] at h
    linarith
  have hpi := primeCounting_le_aux hX
  have heq : 2 * Real.log 4 * X / Real.log X * Real.log X = 2 * Real.log 4 * X := by
    field_simp
  have hs : √(X : ℝ) * Real.log X ≤ 2 * X := by
    calc √(X : ℝ) * Real.log X ≤ √(X : ℝ) * (2 * √(X : ℝ)) :=
      mul_le_mul_of_nonneg_left hlogsqrt hsq.le
      _ = 2 * X := by rw [mul_left_comm, Real.mul_self_sqrt hXpos.le]
  rw [div_le_div_iff₀ hXpos hl]
  nlinarith [mul_le_mul_of_nonneg_right hpi hl.le]

private theorem four_pow_floor_log_le (X : ℕ) (hX : 2 ≤ X) :
    (4 : ℝ) ^ ⌊Real.log X / Real.log 4⌋₊ ≤ X := by
  set K := ⌊Real.log X / Real.log 4⌋₊
  have hXpos : (0 : ℝ) < X := by exact_mod_cast (by omega : 0 < X)
  have hl : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X))
  have hl4 : 0 < Real.log (4 : ℝ) := Real.log_pos (by norm_num)
  have hK : (K : ℝ) ≤ Real.log X / Real.log 4 := Nat.floor_le (div_nonneg hl hl4.le)
  rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num), ← Real.exp_log hXpos]
  apply Real.exp_le_exp.mpr
  simpa [mul_comm] using (le_div_iff₀ hl4).mp hK

/-- A finite exception bound with a free sieve multiplier. The hypothesis
`2 * M * (π(K) + 1) + T ≤ K` ensures that the sieve modulus is at most `X`.
The right side is explicit; no asymptotic or unproved estimates are required. -/
theorem fraction_F_le_add_log_certificate (X T M : ℕ) (hX : 2 ≤ X) (hM : 1 ≤ M)
    (hfit : 2 * (M * (Nat.primeCounting ⌊Real.log X / Real.log 4⌋₊ + 1)) + T ≤
      ⌊Real.log X / Real.log 4⌋₊) :
    (#{n ∈ range X | F n ≤ n + T} : ℝ) / X ≤
      2 / (M : ℝ) + (2 * Real.log 4 + 4) *
      (((M : ℝ) * ((Nat.primeCounting ⌊Real.log X / Real.log 4⌋₊ : ℝ) + 1) + 1) /
        Real.log X) := by
  let K := ⌊Real.log X / Real.log 4⌋₊
  let J := M * (Nat.primeCounting K + 1)
  let z := 2 * J + T
  let Q : ℝ := (∏ q ∈ Nat.primesLE z, q : ℕ)
  have hzK : z ≤ K := hfit
  have hJ1 : 1 ≤ J := le_trans hM (Nat.le_mul_of_pos_right M (by positivity))
  have hMp : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  have hXpos : (0 : ℝ) < X := by exact_mod_cast (by omega : 0 < X)
  have hl : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have hjpos : (0 : ℝ) < (J : ℝ) + 1 := by positivity
  have hQbase : Q ≤ (4 : ℝ) ^ z := by
    change ((∏ q ∈ Nat.primesLE z, q : ℕ) : ℝ) ≤ (4 : ℝ) ^ z
    exact_mod_cast primorial_le_four_pow z
  have hQ : Q ≤ X := hQbase.trans ((pow_le_pow_right₀ (by norm_num) hzK).trans
    (four_pow_floor_log_le X hX))
  have hπ : (Nat.primeCounting z : ℝ) ≤ Nat.primeCounting K := by
    exact_mod_cast Nat.monotone_primeCounting hzK
  have hJmul : (M : ℝ) * ((Nat.primeCounting K : ℝ) + 1) = J := by simp [J]
  have hratio : ((Nat.primeCounting z : ℝ) + 1) / ((J : ℝ) + 1) ≤ 1 / M := by
    rw [div_le_div_iff₀ hjpos hMp, one_mul]
    nlinarith [mul_le_mul_of_nonneg_right hπ hMp.le]
  have hmain : (((X : ℝ) + Q) * ((Nat.primeCounting z : ℝ) + 1) / ((J : ℝ) + 1)) / X
      ≤ 2 / M := by
    rw [div_le_iff₀ hXpos, mul_div_assoc]
    calc ((X : ℝ) + Q) * (((Nat.primeCounting z : ℝ) + 1) / ((J : ℝ) + 1))
        ≤ (2 * (X : ℝ)) * (1 / M) :=
        mul_le_mul (by linarith) hratio (by positivity) (by positivity)
      _ = (2 / (M : ℝ)) * X := by ring
  have hcount := mul_le_mul_of_nonneg_left (primeCounting_div_le_inv_log hX) hjpos.le
  have hsmall : (2 * (J : ℝ) + 2) / X ≤ 2 * (((J : ℝ) + 1) / Real.log X) := by
    rw [show 2 * (J : ℝ) + 2 = 2 * ((J : ℝ) + 1) by ring, ← mul_div_assoc]
    apply div_le_div_of_nonneg_left (by positivity) hl
    exact Real.log_le_self hXpos.le
  have hb := div_le_div_of_nonneg_right (card_F_le_add_le T J X hJ1) hXpos.le
  rw [add_div, add_div, mul_div_assoc ((J : ℝ) + 1)] at hb
  change (((X : ℝ) + (∏ q ∈ Nat.primesLE (2 * J + T), q : ℕ)) *
      ((Nat.primeCounting (2 * J + T) : ℝ) + 1) / ((J : ℝ) + 1)) / X ≤ 2 / M at hmain
  have hev : ((J : ℝ) + 1) * ((2 * Real.log 4 + 2) / Real.log X) +
      2 * (((J : ℝ) + 1) / Real.log X) =
      (2 * Real.log 4 + 4) * (((J : ℝ) + 1) / Real.log X) := by ring
  change _ ≤ 2 / (M : ℝ) + (2 * Real.log 4 + 4) *
      (((M : ℝ) * ((Nat.primeCounting K : ℝ) + 1) + 1) / Real.log X)
  rw [hJmul]
  linarith

/-- Automatic multiplier selection gives a finite square-root error bound.
Here `K = ⌊log X / log 4⌋` and `P = π(K) + 1`. The buffer condition on `T`
ensures that the optimized sieve fits below `K`. -/
theorem fraction_F_le_add_log_sqrt (X T : ℕ) (hX : 2 ≤ X)
    (hsmall : 4 * ((Nat.primeCounting ⌊Real.log X / Real.log 4⌋₊ : ℝ) + 1) ≤ Real.log X)
    (hfit : 2 * Real.log X *
        √(((Nat.primeCounting ⌊Real.log X / Real.log 4⌋₊ : ℝ) + 1) / Real.log X) + T ≤
        (⌊Real.log X / Real.log 4⌋₊ : ℕ)) :
    (#{n ∈ range X | F n ≤ n + T} : ℝ) / X ≤
      (2 * Real.log 4 + 8) *
        √(((Nat.primeCounting ⌊Real.log X / Real.log 4⌋₊ : ℝ) + 1) / Real.log X) +
        (2 * Real.log 4 + 4) / Real.log X := by
  let L := Real.log (X : ℝ)
  let K := ⌊L / Real.log 4⌋₊
  let P : ℝ := Nat.primeCounting K + 1
  let s := √(P / L)
  have hL : 0 < L := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have hP : 0 < P := by dsimp [P]; positivity
  have hs : 0 < s := Real.sqrt_pos.mpr (div_pos hP hL)
  have hsq : s ^ 2 = P / L := Real.sq_sqrt (by positivity)
  have hsqL : s ^ 2 * L = P := (eq_div_iff hL.ne').mp hsq
  have hsHalf : s ≤ 1 / 2 := by
    have hsmall' : 4 * P ≤ L := hsmall
    have hz : P / L ≤ 1 / 4 := by
      rw [div_le_iff₀ hL]
      linarith
    nlinarith
  let M := ⌊1 / s⌋₊
  have hMhi : (M : ℝ) ≤ 1 / s := Nat.floor_le (by positivity)
  have hMlo : 1 / s < (M : ℝ) + 1 := Nat.lt_floor_add_one _
  have htwo : (2 : ℝ) ≤ 1 / s := by rw [le_div_iff₀ hs]; linarith
  have hMreal : (0 : ℝ) < M := by linarith
  have hM : 1 ≤ M := by exact_mod_cast (show 0 < (M : ℝ) by exact hMreal)
  have hMs : (M : ℝ) * s ≤ 1 := (le_div_iff₀ hs).mp hMhi
  have hprod : (M : ℝ) * P ≤ L * s := by
    rw [← hsqL]
    calc (M : ℝ) * (s ^ 2 * L) = ((M : ℝ) * s) * (L * s) := by ring
      _ ≤ L * s := by simpa only [one_mul] using
        mul_le_mul_of_nonneg_right hMs (mul_nonneg hL.le hs.le)
  have hfitN : 2 * (M * (Nat.primeCounting K + 1)) + T ≤ K := by
    have h' : 2 * L * s + (T : ℝ) ≤ K := hfit
    have hp : 2 * ((M : ℝ) * P) + (T : ℝ) ≤ K := by linarith
    dsimp [P] at hp
    exact_mod_cast hp
  have hmerr : (2 : ℝ) / M ≤ 4 * s := by
    have h := (div_lt_iff₀ hs).mp hMlo
    rw [div_le_iff₀ hMreal]
    nlinarith
  have hperr : ((M : ℝ) * P + 1) / L ≤ s + 1 / L := by
    rw [div_le_iff₀ hL]
    have heq : (s + 1 / L) * L = L * s + 1 := by field_simp
    rw [heq]
    linarith
  have hc : 0 ≤ 2 * Real.log 4 + 4 := by positivity
  have hb := fraction_F_le_add_log_certificate X T M hX hM hfitN
  change _ ≤ 2 / (M : ℝ) + (2 * Real.log 4 + 4) * (((M : ℝ) * P + 1) / L) at hb
  have hmul := mul_le_mul_of_nonneg_left hperr hc
  change _ ≤ (2 * Real.log 4 + 8) * s + (2 * Real.log 4 + 4) / L
  have hsum : 4 * s + (2 * Real.log 4 + 4) * (s + 1 / L) =
      (2 * Real.log 4 + 8) * s + (2 * Real.log 4 + 4) / L := by ring
  linarith

private theorem tendsto_primeCounting_log_cutoff_div :
    Tendsto
      (fun X : ℕ => (Nat.primeCounting ⌊Real.log X / Real.log 4⌋₊ : ℝ) / Real.log X)
      atTop (𝓝 0) := by
  have hlog4 : 0 < Real.log (4 : ℝ) := Real.log_pos (by norm_num)
  have hlog : Tendsto (fun X : ℕ => Real.log (X : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  set K : ℕ → ℕ := fun X => ⌊Real.log X / Real.log 4⌋₊ with hKdef
  have hK : Tendsto K atTop atTop := by
    exact tendsto_nat_floor_atTop.comp (hlog.atTop_div_const hlog4)
  have h := ((tendsto_primeCounting_div.comp hK).const_mul (1 / Real.log 4))
  rw [mul_zero] at h
  refine squeeze_zero' (Eventually.of_forall fun X => by positivity) ?_ h
  filter_upwards [eventually_ge_atTop 2, hK.eventually (eventually_ge_atTop 1)] with X hX hKX
  have hl : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have hKpos : (0 : ℝ) < K X := by exact_mod_cast (by omega : 0 < K X)
  have hKle : (K X : ℝ) ≤ Real.log X / Real.log 4 := Nat.floor_le (div_nonneg hl.le hlog4.le)
  have hKratio : (K X : ℝ) / Real.log X ≤ 1 / Real.log 4 := by
    apply (div_le_iff₀ hl).mpr
    convert hKle using 1
    ring
  calc (Nat.primeCounting (K X) : ℝ) / Real.log X
      = ((K X : ℝ) / Real.log X) * ((Nat.primeCounting (K X) : ℝ) / K X) := by
        field_simp
    _ ≤ (1 / Real.log 4) * ((Nat.primeCounting (K X) : ℝ) / K X) :=
      mul_le_mul_of_nonneg_right hKratio (by positivity)

/-- The adaptive cutoff removes a sublogarithmic buffer from the primorial ceiling. -/
noncomputable def logThresholdNearEdge (X : ℕ) : ℕ :=
  let L := Real.log (X : ℝ)
  let K := ⌊L / Real.log 4⌋₊
  ⌊(K : ℝ) - 2 * L * √(((Nat.primeCounting K : ℝ) + 1) / L)⌋₊

/-- A single almost-all lower threshold attains the leading coefficient `1 / log 4`
as a limit, while retaining an explicit finite bound on its exceptions. -/
theorem logThresholdNearEdge_spec :
    Tendsto (fun X : ℕ => (logThresholdNearEdge X : ℝ) / Real.log X) atTop
      (𝓝 (1 / Real.log 4)) ∧
    Tendsto
      (fun X : ℕ => (#{n ∈ range X | F n ≤ n + logThresholdNearEdge X} : ℝ) / X)
      atTop (𝓝 0) := by
  let L : ℕ → ℝ := fun X => Real.log X
  let K : ℕ → ℕ := fun X => ⌊L X / Real.log 4⌋₊
  let A : ℕ → ℝ := fun X => ((Nat.primeCounting (K X) : ℝ) + 1) / L X
  let s : ℕ → ℝ := fun X => √(A X)
  let B : ℕ → ℝ := fun X => K X - 2 * L X * s X
  have h4 : 0 < Real.log (4 : ℝ) := Real.log_pos (by norm_num)
  have hlim : Tendsto L atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hinv : Tendsto (fun X => 1 / L X) atTop (𝓝 (0 : ℝ)) :=
    tendsto_const_nhds.div_atTop hlim
  have hA : Tendsto A atTop (𝓝 0) := by
    have h := tendsto_primeCounting_log_cutoff_div.add hinv
    rw [add_zero] at h
    refine h.congr (fun X => ?_)
    dsimp [A, K, L]
    rw [add_div]
  have hs : Tendsto s atTop (𝓝 0) := by simpa [s] using hA.sqrt
  have hKerror : Tendsto
      (fun X => 1 / Real.log 4 - (K X : ℝ) / L X) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ hinv
    · filter_upwards [hlim.eventually (eventually_gt_atTop 0)] with X hl
      have h := Nat.floor_le (div_nonneg hl.le h4.le)
      change (K X : ℝ) ≤ L X / Real.log 4 at h
      rw [sub_nonneg, div_le_iff₀ hl]
      convert h using 1
      ring
    · filter_upwards [hlim.eventually (eventually_gt_atTop 0)] with X hl
      have h := Nat.lt_floor_add_one (L X / Real.log 4)
      change L X / Real.log 4 < (K X : ℝ) + 1 at h
      have heq : (1 / Real.log 4 - (K X : ℝ) / L X) * L X =
          L X / Real.log 4 - K X := by field_simp
      rw [le_div_iff₀ hl, heq]
      linarith
  have hKratio : Tendsto (fun X => (K X : ℝ) / L X) atTop (𝓝 (1 / Real.log 4)) := by
    have h := (tendsto_const_nhds (x := 1 / Real.log 4)).sub hKerror
    simpa only [sub_zero, sub_sub_cancel] using h
  have hBratio : Tendsto (fun X => B X / L X) atTop (𝓝 (1 / Real.log 4)) := by
    have h := hKratio.sub (hs.const_mul (2 : ℝ))
    rw [mul_zero, sub_zero] at h
    refine h.congr' ?_
    filter_upwards [hlim.eventually (eventually_gt_atTop 0)] with X hl
    dsimp [B]
    field_simp
  have hB : ∀ᶠ X in atTop, 0 ≤ B X := by
    filter_upwards [hlim.eventually (eventually_gt_atTop 0),
      hBratio.eventually (lt_mem_nhds (one_div_pos.mpr h4))] with X hl hb
    have hp := (lt_div_iff₀ hl).mp hb
    simpa only [zero_mul] using hp.le
  have hfloorerr : Tendsto
      (fun X => B X / L X - (logThresholdNearEdge X : ℝ) / L X) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ hinv
    · filter_upwards [hB, hlim.eventually (eventually_gt_atTop 0)] with X hb hl
      exact sub_nonneg.mpr (div_le_div_of_nonneg_right (Nat.floor_le hb) hl.le)
    · filter_upwards [hlim.eventually (eventually_gt_atTop 0)] with X hl
      have h := Nat.lt_floor_add_one (B X)
      change B X < (logThresholdNearEdge X : ℝ) + 1 at h
      rw [← sub_div, div_le_div_iff_of_pos_right hl]
      linarith
  constructor
  · have h := hBratio.sub hfloorerr
    simpa only [sub_zero, sub_sub_cancel, L] using h
  · have hbound := (hs.const_mul (2 * Real.log 4 + 8)).add
      (hinv.const_mul (2 * Real.log 4 + 4))
    simp only [mul_zero, add_zero] at hbound
    refine squeeze_zero' (Eventually.of_forall fun X => by positivity) ?_ hbound
    filter_upwards [eventually_ge_atTop 2, hB,
      hA.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1/4))] with X hX hb ha
    have hl : 0 < L X := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
    have hs' : 4 * ((Nat.primeCounting (K X) : ℝ) + 1) ≤ L X := by
      have ha' : ((Nat.primeCounting (K X) : ℝ) + 1) / L X < 1 / 4 := ha
      have ht := (div_lt_iff₀ hl).mp ha'
      linarith
    have hfit : 2 * L X * s X + (logThresholdNearEdge X : ℝ) ≤ K X := by
      have hfl : (logThresholdNearEdge X : ℝ) ≤ B X := Nat.floor_le hb
      dsimp [B] at hfl
      linarith
    have hf := fraction_F_le_add_log_sqrt X (logThresholdNearEdge X) hX hs' hfit
    change _ ≤ (2 * Real.log 4 + 8) * s X + (2 * Real.log 4 + 4) / L X at hf
    convert hf using 1
    ring

/-- The density-zero result extends to a fixed positive multiple of `log X`:
for each `c < 1 / log 4`, any natural-valued threshold bounded eventually by `c log X`
has a density-zero exceptional set in `[0,X)`. The proof is unconditional. -/
theorem density_F_le_add_of_eventually_le_log (T : ℕ → ℕ) (c : ℝ)
    (hc : c < 1 / Real.log 4)
    (hT : ∀ᶠ X : ℕ in atTop, (T X : ℝ) ≤ c * Real.log X) :
    Tendsto (fun X : ℕ => (#{n ∈ range X | F n ≤ n + T X} : ℝ) / X) atTop (𝓝 0) := by
  have hlog4 : 0 < Real.log (4 : ℝ) := Real.log_pos (by norm_num)
  have hlog : Tendsto (fun X : ℕ => Real.log (X : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  set K : ℕ → ℕ := fun X => ⌊Real.log X / Real.log 4⌋₊ with hKdef
  have hprime : Tendsto (fun X : ℕ => (Nat.primeCounting (K X) : ℝ) / Real.log X)
      atTop (𝓝 0) := tendsto_primeCounting_log_cutoff_div
  have hinv : Tendsto (fun X : ℕ => 1 / Real.log X) atTop (𝓝 (0 : ℝ)) :=
    tendsto_const_nhds.div_atTop hlog
  rw [tendsto_order]
  refine ⟨fun a ha => Eventually.of_forall fun X => lt_of_lt_of_le ha (by positivity), ?_⟩
  intro ε hε
  -- Use a separate fixed multiplier for each desired error tolerance.
  -- This keeps J small enough logarithmically while dominating π(2J + T).
  obtain ⟨M, hM⟩ := exists_nat_gt (4 / ε)
  have hMp : 0 < (M : ℝ) := lt_trans (by positivity) hM
  have hM1 : 1 ≤ M := by
    have : 0 < M := by exact_mod_cast hMp
    omega
  have hMε : (2 : ℝ) / M < ε / 2 := by
    rw [div_lt_iff₀ hε] at hM
    rw [div_lt_iff₀ hMp]
    nlinarith
  let J : ℕ → ℕ := fun X => M * (Nat.primeCounting (K X) + 1)
  have hJ1 (X : ℕ) : 1 ≤ J X := le_trans hM1 (Nat.le_mul_of_pos_right M (by positivity))
  have hJlim : Tendsto (fun X : ℕ => ((J X : ℝ) + 1) / Real.log X) atTop (𝓝 0) := by
    have h := ((hprime.add hinv).const_mul (M : ℝ)).add hinv
    simp only [add_zero, mul_zero] at h
    refine h.congr (fun X => ?_)
    push_cast [J]
    ring
  have hslack : 0 < 1 / Real.log 4 - c := sub_pos.mpr hc
  have hJsmall : ∀ᶠ X : ℕ in atTop, 2 * (((J X : ℝ) + 1) / Real.log X) <
      1 / Real.log 4 - c := by
    have h := hJlim.const_mul (2 : ℝ)
    rw [mul_zero] at h
    exact h.eventually (gt_mem_nhds hslack)
  have htail : ∀ᶠ X : ℕ in atTop,
      (2 * Real.log 4 + 4) * (((J X : ℝ) + 1) / Real.log X) < ε / 2 := by
    have h := hJlim.const_mul (2 * Real.log 4 + 4)
    rw [mul_zero] at h
    exact h.eventually (gt_mem_nhds (half_pos hε))
  filter_upwards [eventually_ge_atTop 2, hT, hJsmall, htail] with X hX hTX hJX htailX
  have hl : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  let z := 2 * J X + T X
  have hzK : z ≤ K X := by
    apply (Nat.le_floor_iff (div_nonneg hl.le hlog4.le)).mpr
    have hj' : 2 * ((J X : ℝ) + 1) / Real.log X < 1 / Real.log 4 - c := by
      simpa only [mul_div_assoc] using hJX
    have hj := (div_lt_iff₀ hl).mp hj'
    push_cast [z]
    calc 2 * (J X : ℝ) + T X ≤ 2 * ((J X : ℝ) + 1) + c * Real.log X := by linarith
      _ ≤ Real.log X / Real.log 4 := by
        have heq : (1 / Real.log 4 - c) * Real.log X + c * Real.log X =
            Real.log X / Real.log 4 := by ring
        linarith
  have hf := fraction_F_le_add_log_certificate X (T X) M hX hM1 hzK
  change _ ≤ 2 / (M : ℝ) + (2 * Real.log 4 + 4) *
      (((M : ℝ) * ((Nat.primeCounting (K X) : ℝ) + 1) + 1) / Real.log X) at hf
  have hJmul : (M : ℝ) * ((Nat.primeCounting (K X) : ℝ) + 1) = J X := by
    simp [J]
  rw [hJmul] at hf
  linarith

/-- A lower bound in terms of `n` itself, not just the averaging endpoint:
for every `0 ≤ c < 1 / log 4`, the exceptions to `F(n) > n + ⌊c log n⌋`
have natural density zero. -/
theorem density_F_le_add_floor_log (c : ℝ) (hc0 : 0 ≤ c) (hc : c < 1 / Real.log 4) :
    Tendsto
      (fun X : ℕ => (#{n ∈ range X | F n ≤ n + ⌊c * Real.log n⌋₊} : ℝ) / X)
      atTop (𝓝 0) := by
  let T : ℕ → ℕ := fun X => ⌊c * Real.log X⌋₊
  have hT : ∀ᶠ X : ℕ in atTop, (T X : ℝ) ≤ c * Real.log X := by
    filter_upwards [eventually_ge_atTop 1] with X hX
    have hln : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast hX)
    exact Nat.floor_le (mul_nonneg hc0 hln)
  refine squeeze_zero' (Eventually.of_forall fun X => by positivity) ?_
    (density_F_le_add_of_eventually_le_log T c hc hT)
  refine Eventually.of_forall fun X => div_le_div_of_nonneg_right ?_ (by positivity)
  exact_mod_cast (show #{n ∈ range X | F n ≤ n + ⌊c * Real.log n⌋₊} ≤
      #{n ∈ range X | F n ≤ n + T X} from card_le_card (by
    intro n hn
    obtain ⟨hnX, hb⟩ := mem_filter.mp hn
    refine mem_filter.mpr ⟨hnX, hb.trans (Nat.add_le_add_left ?_ n)⟩
    rcases n.eq_zero_or_pos with rfl | hnpos
    · simp [T]
    · exact Nat.floor_mono (mul_le_mul_of_nonneg_left
        (Real.log_le_log (by exact_mod_cast hnpos) (by exact_mod_cast (mem_range.mp hnX).le))
        hc0)))

/-- In particular, the exceptions to the half-logarithmic lower bound have natural density zero. -/
theorem density_F_le_half_log :
    Tendsto
      (fun X : ℕ => (#{n ∈ range X | F n ≤ n + ⌊(1 / 2 : ℝ) * Real.log n⌋₊} : ℝ) / X)
      atTop (𝓝 0) := by
  apply density_F_le_add_floor_log (1 / 2) (by norm_num)
  have hlog4 : 0 < Real.log (4 : ℝ) := Real.log_pos (by norm_num)
  have hlog4lt : Real.log (4 : ℝ) < 2 := by
    have h := Real.log_lt_sub_one_of_pos (by norm_num : 0 < (2 : ℝ)) (by norm_num)
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
    norm_num
    linarith
  apply (lt_div_iff₀ hlog4).mpr
  linarith

/-- The instances of Erdős 430 whose whole sequence consists of primes
have natural density zero. This is not the assertion that they are finite. -/
theorem density_all_terms_prime :
    Tendsto
      (fun X : ℕ => (#{n ∈ range X | ∀ m ∈ terms n, m.Prime} : ℝ) / X)
      atTop (𝓝 0) := by
  have hT : ∀ᶠ X : ℕ in atTop, ((0 : ℕ) : ℝ) ≤ 0 * Real.log X := by simp
  have hc : (0 : ℝ) < 1 / Real.log 4 :=
    one_div_pos.mpr (Real.log_pos (by norm_num))
  simpa only [forall_terms_prime_iff, add_zero] using
    density_F_le_add_of_eventually_le_log (fun _ => 0) 0 hc hT

end Erdos430

#print axioms Erdos430.density_F_le_add_of_eventually_le_log

#print axioms Erdos430.density_F_le_add_floor_log

#print axioms Erdos430.density_F_le_half_log

#print axioms Erdos430.fraction_F_le_add_log_certificate
#print axioms Erdos430.density_all_terms_prime

#print axioms Erdos430.fraction_F_le_add_log_sqrt

#print axioms Erdos430.logThresholdNearEdge_spec
