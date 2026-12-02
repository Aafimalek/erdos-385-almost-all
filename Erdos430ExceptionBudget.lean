module

public import Erdos430SurplusWitness

@[expose] public section

namespace Erdos430

/-- The pointwise loss relative to a square-root benchmark cannot exceed the
entire exceptional count for that benchmark, plus one. The last
`sqrtExceptionCount c n + 1` integers cannot all be exceptions. -/
theorem sqrt_surplus_ge_of_exception_budget {c : ℝ} (hc : 0 ≤ c) (hc1 : c ≤ 1)
    {n : ℕ} (hn : 7 ≤ n) :
    (n : ℝ) + c * √(n : ℝ) - (sqrtExceptionCount c n : ℝ) - 1 ≤ F n := by
  let k := sqrtExceptionCount c n
  change (n : ℝ) + c * √(n : ℝ) - (k : ℝ) - 1 ≤ F n
  have hnR : (7 : ℝ) ≤ n := by exact_mod_cast hn
  have hs := Real.sqrt_nonneg (n : ℝ)
  have hn_sq := Real.sq_sqrt (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
  have hbase : (n : ℝ) ≤ F n := by
    have h : n ≤ F n := by
      by_cases hpar : n % 2 = 0
      · exact le_F_of_even (by omega) hpar
      · exact (lt_F_of_odd hn (by omega)).le
    exact_mod_cast h
  have hcs : c * √(n : ℝ) ≤ √(n : ℝ) := by nlinarith [mul_le_mul_of_nonneg_right hc1 hs]
  by_cases hk : √(n : ℝ) ≤ k
  · linarith
  have hknR : (k : ℝ) ≤ n := by
    have hsN : √(n : ℝ) ≤ n := by
      by_contra! h
      nlinarith [mul_pos (sub_pos.mpr h) (show 0 < √(n : ℝ) + n by linarith)]
    linarith
  have hkn : k ≤ n := by exact_mod_cast hknR
  let S := (Finset.range (n + 1)).filter (fun m : ℕ => (F m : ℝ) < m + c * √(m : ℝ))
  have hS : S.card = k := rfl
  have hcard : (Finset.Icc (n - k) n).card = k + 1 := by rw [Nat.card_Icc]; omega
  have hex : ∃ m ∈ Finset.Icc (n - k) n, m ∉ S := by
    by_contra! h
    have hle := Finset.card_le_card (show Finset.Icc (n - k) n ⊆ S from h)
    omega
  obtain ⟨m, hm, hmS⟩ := hex
  obtain ⟨hmlo, hmhi⟩ := Finset.mem_Icc.mp hm
  have hmgood : (m : ℝ) + c * √(m : ℝ) ≤ F m := by
    apply le_of_not_gt
    intro h
    exact hmS (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), h⟩)
  have hmNR : (m : ℝ) ≤ n := by exact_mod_cast hmhi
  have hNM : (n : ℝ) ≤ (m : ℝ) + k := by exact_mod_cast (show n ≤ m + k by omega)
  have hsm := Real.sqrt_le_sqrt hmNR
  have hmp := Real.sqrt_nonneg (m : ℝ)
  have hm_sq := Real.sq_sqrt (Nat.cast_nonneg m : (0 : ℝ) ≤ m)
  have hdiff : √(n : ℝ) - √(m : ℝ) ≤ 1 := by
    by_contra! h
    have hprod := mul_lt_mul_of_pos_right h (show 0 < √(n : ℝ) + √(m : ℝ) by
      linarith [Real.sqrt_pos.2 (show (0 : ℝ) < n by linarith)])
    nlinarith
  have hcost : c * (√(n : ℝ) - √(m : ℝ)) ≤ 1 :=
    (mul_le_mul_of_nonneg_left hdiff hc).trans (by simpa using hc1)
  have hmono : (F m : ℝ) ≤ F n := by exact_mod_cast F_mono hmhi
  nlinarith

/-- A failure at benchmark coefficient `a` requires an exceptional count at
coefficient `c` strictly larger than the benchmark gap minus one. -/
theorem exception_budget_lt_of_sqrt_failure {a c : ℝ} (hc : 0 ≤ c) (hc1 : c ≤ 1)
    {n : ℕ} (hn : 7 ≤ n) (h : (F n : ℝ) < (n : ℝ) + a * √(n : ℝ)) :
    (c - a) * √(n : ℝ) - 1 < (sqrtExceptionCount c n : ℝ) := by
  have H := sqrt_surplus_ge_of_exception_budget hc hc1 hn
  nlinarith

/-- It is enough for the exceptional count to fall below the full benchmark
`c * √n` by a gap that tends to infinity. The gap need not be a fixed
fraction of the square root. -/
theorem eventual_problems_of_diverging_exception_budget {c : ℝ}
    (hc : 0 ≤ c) (hc1 : c ≤ 1)
    (hcount : Filter.Tendsto (fun n : ℕ => c * √(n : ℝ) - (sqrtExceptionCount c n : ℝ))
      Filter.atTop Filter.atTop) :
    (∀ᶠ n in Filter.atTop, ¬ ∀ m ∈ terms n, m.Prime) ∧
      Filter.Tendsto (fun n => F n - n) Filter.atTop Filter.atTop := by
  apply eventual_problems_of_surplus
    (s := fun n => c * √(n : ℝ) - (sqrtExceptionCount c n : ℝ) - 1)
  · apply Filter.tendsto_atTop.2
    intro K
    filter_upwards [Filter.tendsto_atTop.1 hcount (K + 1)] with n hn
    linarith
  · filter_upwards [Filter.eventually_ge_atTop (7 : ℕ)] with n hn
    linarith [sqrt_surplus_ge_of_exception_budget hc hc1 hn]

/-- A count bound with a smaller leading square-root coefficient suffices
for the first two eventual questions, including #430. -/
theorem eventual_problems_of_exception_budget {b c : ℝ}
    (hb : b < c) (hc : 0 < c) (hc1 : c ≤ 1)
    (hcount : ∀ᶠ n : ℕ in Filter.atTop,
      (sqrtExceptionCount c n : ℝ) ≤ b * √(n : ℝ)) :
    (∀ᶠ n in Filter.atTop, ¬ ∀ m ∈ terms n, m.Prime) ∧
      Filter.Tendsto (fun n => F n - n) Filter.atTop Filter.atTop := by
  apply eventual_problems_of_sqrt_surplus (c := (c - b) / 2) (by linarith)
  let K : ℕ := ⌈(2 / (c - b)) ^ 2⌉₊
  filter_upwards [hcount, Filter.eventually_ge_atTop (7 : ℕ),
    Filter.eventually_ge_atTop K] with n hN hn hK
  have h1 : (2 / (c - b)) ^ 2 ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hK)
  have hs : 2 / (c - b) ≤ √(n : ℝ) := by
    have h := Real.sqrt_le_sqrt h1
    rwa [Real.sqrt_sq (by positivity)] at h
  have hmul := (div_le_iff₀ (sub_pos.mpr hb)).mp hs
  have H := sqrt_surplus_ge_of_exception_budget hc.le hc1 hn
  nlinarith

end Erdos430

/-- info: 'Erdos430.sqrt_surplus_ge_of_exception_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Erdos430.sqrt_surplus_ge_of_exception_budget
/-- info: 'Erdos430.exception_budget_lt_of_sqrt_failure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Erdos430.exception_budget_lt_of_sqrt_failure
/-- info: 'Erdos430.eventual_problems_of_exception_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Erdos430.eventual_problems_of_exception_budget

/-- info: 'Erdos430.eventual_problems_of_diverging_exception_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Erdos430.eventual_problems_of_diverging_exception_budget
