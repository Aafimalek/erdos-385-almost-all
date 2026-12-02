module

public import RatDedekindAudit
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Complex.Convex
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Tactic.NormNum

public section

open Complex Set Filter
open scoped Topology

private theorem ratContinuation_on {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f ({1}ᶜ : Set ℂ))
    (hEq : ∀ s : ℂ, 1 < s.re → f s = NumberField.dedekindZeta ℚ s)
    {U : Set ℂ} (hopen : IsOpen U) (hconn : IsPreconnected U)
    (hsub : U ⊆ ({1}ᶜ : Set ℂ))
    {w : ℂ} (hw : w ∈ U) (hwr : 1 < w.re) :
    EqOn f riemannZeta U := by
  have ha := (hf.mono hsub).analyticOnNhd hopen
  have hz := (differentiableOn_riemannZeta.mono hsub).analyticOnNhd hopen
  have hr : ∀ᶠ z in 𝓝 w, 1 < z.re :=
    (isOpen_lt continuous_const continuous_re).mem_nhds hwr
  exact ha.eqOn_of_preconnected_of_eventuallyEq hz hconn hw
    (hr.mono fun z hz' => (hEq z hz').trans
      (RatDedekindAudit.dedekindZeta_rat_eq_riemannZeta hz'))

theorem ratContinuation_eq {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f ({1}ᶜ : Set ℂ))
    (hEq : ∀ s : ℂ, 1 < s.re → f s = NumberField.dedekindZeta ℚ s)
    {z : ℂ} (hzim : z.im ≠ 0) : f z = riemannZeta z := by
  rcases lt_or_gt_of_ne hzim with hneg | hpos
  · let U : Set ℂ := {s | s.im < 0}
    have ho : IsOpen U := isOpen_lt continuous_im continuous_const
    have hc : Convex ℝ U := convex_halfSpace_im_lt 0
    have hs : U ⊆ ({1}ᶜ : Set ℂ) := by
      intro x hx
      change x.im < 0 at hx
      have : x ≠ 1 := by intro h; rw [h] at hx; norm_num at hx
      simpa only [Set.mem_compl_iff, Set.mem_singleton_iff] using this
    exact ratContinuation_on hf hEq ho hc.isPreconnected hs
      (w := (2 : ℂ) - I) (by change ((2 : ℂ) - I).im < 0; norm_num [Complex.sub_im])
      (by norm_num [Complex.sub_re]) hneg
  · let U : Set ℂ := {s | 0 < s.im}
    have ho : IsOpen U := isOpen_lt continuous_const continuous_im
    have hc : Convex ℝ U := convex_halfSpace_im_gt 0
    have hs : U ⊆ ({1}ᶜ : Set ℂ) := by
      intro x hx
      change 0 < x.im at hx
      have : x ≠ 1 := by intro h; rw [h] at hx; norm_num at hx
      simpa only [Set.mem_compl_iff, Set.mem_singleton_iff] using this
    exact ratContinuation_on hf hEq ho hc.isPreconnected hs
      (w := (2 : ℂ) + I) (by change 0 < ((2 : ℂ) + I).im; norm_num [Complex.add_im])
      (by norm_num [Complex.add_re]) hpos
