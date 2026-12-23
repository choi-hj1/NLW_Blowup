module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Tactic.Linarith
import NLW.Oscillator.ComplexIterates
import NLW.Oscillator.IterateFactorial
import NLW.Oscillator.IterateSolution

/-! # Holomorphic solutions of complex linear equations on rectangles -/

public section

open Complex Set

namespace NLW

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- A bounded holomorphic operator field on an open rectangle has a holomorphic solution
with any prescribed value at any point of the rectangle. -/
theorem exists_holomorphic_linear_ode_on_rectangle {a b c d K : ℝ}
    {A : ℂ → E →L[ℂ] E} {z₀ : ℂ}
    (hA : DifferentiableOn ℂ A (Ioo a b ×ℂ Ioo c d))
    (hK : ∀ z ∈ Ioo a b ×ℂ Ioo c d, ‖A z‖ ≤ K)
    (hz₀ : z₀ ∈ Ioo a b ×ℂ Ioo c d) (v : E) :
    ∃ Y : ℂ → E, Y z₀ = v ∧ AnalyticOnNhd ℂ Y (Ioo a b ×ℂ Ioo c d) ∧
      ∀ z ∈ Ioo a b ×ℂ Ioo c d, HasDerivAt Y (A z (Y z)) z := by
  have hopen : IsOpen (Ioo a b ×ℂ Ioo c d) := isOpen_Ioo.reProdIm isOpen_Ioo
  have hbounded : Bornology.IsBounded (Ioo a b ×ℂ Ioo c d) :=
    (Metric.isBounded_Ioo _ _).reProdIm (Metric.isBounded_Ioo _ _)
  have hconvex : Convex ℝ (Ioo a b ×ℂ Ioo c d) := by
    change Convex ℝ (equivRealProdLm.toLinearMap ⁻¹' (Ioo a b ×ˢ Ioo c d))
    exact ((convex_Ioo (𝕜 := ℝ) a b).prod (convex_Ioo c d)).linear_preimage
      equivRealProdLm.toLinearMap
  obtain ⟨F, hzero, hbase, hderiv⟩ := exists_complex_iterates_on_rectangle hA hz₀ v
  have hfactorial (n : ℕ) (z : ℂ) (hz : z ∈ Ioo a b ×ℂ Ioo c d) :=
    norm_iterate_le_factorial hconvex hz₀ hK hzero hbase hderiv n hz
  obtain ⟨hYderiv, hYbase⟩ := iterate_tsum_solves_linear_ode hopen hbounded hz₀
    ((norm_nonneg _).trans (hK z₀ hz₀)) hK hzero hbase hderiv hfactorial
  have hYdiff : DifferentiableOn ℂ (fun z => ∑' n, F n z) (Ioo a b ×ℂ Ioo c d) :=
    fun z hz => (hYderiv z hz).differentiableAt.differentiableWithinAt
  exact ⟨_, hYbase, hYdiff.analyticOnNhd hopen, hYderiv⟩

private theorem abs_sub_min_max_le {a b x ε : ℝ}
    (hx : x ∈ Icc (a - ε) (b + ε)) (hε : 0 ≤ ε) :
    |x - min b (max a x)| ≤ ε := by
  obtain ⟨hlo, hhi⟩ := hx
  apply abs_le.mpr
  constructor
  · have h : min b (max a x) ≤ x + ε :=
      (min_le_right _ _).trans (max_le (by linarith only [hlo]) (by linarith only [hε]))
    linarith only [h]
  · have h : x - ε ≤ min b (max a x) :=
      le_min (by linarith only [hhi]) ((by linarith only [hε] : x - ε ≤ x).trans
        (le_max_right _ _))
    linarith only [h]

private theorem exists_enlarged_closed_rectangle_subset {a b c d : ℝ} {U : Set ℂ}
    (hab : a ≤ b) (hcd : c ≤ d) (hU : IsOpen U) (hsub : Icc a b ×ℂ Icc c d ⊆ U) :
    ∃ ε : ℝ, 0 < ε ∧ Icc (a - ε) (b + ε) ×ℂ Icc (c - ε) (d + ε) ⊆ U := by
  have hcompact : IsCompact (Icc a b ×ℂ Icc c d) := isCompact_Icc.reProdIm isCompact_Icc
  obtain ⟨δ, hδ, hthick⟩ := hcompact.exists_cthickening_subset_open hU hsub
  refine ⟨δ / 2, half_pos hδ, fun z hz => hthick ?_⟩
  let w : ℂ := ⟨min b (max a z.re), min d (max c z.im)⟩
  have hw : w ∈ Icc a b ×ℂ Icc c d :=
    ⟨⟨le_min hab (le_max_left _ _), min_le_left _ _⟩,
      ⟨le_min hcd (le_max_left _ _), min_le_left _ _⟩⟩
  apply Metric.mem_cthickening_of_dist_le z w δ _ hw
  rw [dist_eq_norm]
  calc
    ‖z - w‖ ≤ |(z - w).re| + |(z - w).im| := norm_le_abs_re_add_abs_im _
    _ ≤ δ / 2 + δ / 2 := by
      rw [sub_re, sub_im]
      exact add_le_add (abs_sub_min_max_le hz.1 (half_pos hδ).le)
        (abs_sub_min_max_le hz.2 (half_pos hδ).le)
    _ = δ := add_halves _

/-- If the coefficient is holomorphic near a closed rectangle, the solution with prescribed
data anywhere in that rectangle is holomorphic and satisfies the equation on an open rectangle
obtained by moving all four sides out by the same positive amount. -/
theorem exists_holomorphic_linear_ode_near_closed_rectangle {a b c d : ℝ}
    {A : ℂ → E →L[ℂ] E} {z₀ : ℂ} (hA : AnalyticOnNhd ℂ A (Icc a b ×ℂ Icc c d))
    (hz₀ : z₀ ∈ Icc a b ×ℂ Icc c d) (v : E) :
    ∃ (ε : ℝ) (Y : ℂ → E), 0 < ε ∧ Y z₀ = v ∧
      AnalyticOnNhd ℂ Y (Ioo (a - ε) (b + ε) ×ℂ Ioo (c - ε) (d + ε)) ∧
      ∀ z ∈ Ioo (a - ε) (b + ε) ×ℂ Ioo (c - ε) (d + ε),
        HasDerivAt Y (A z (Y z)) z := by
  have hab : a ≤ b := hz₀.1.1.trans hz₀.1.2
  have hcd : c ≤ d := hz₀.2.1.trans hz₀.2.2
  obtain ⟨ε, hε, hsub⟩ := exists_enlarged_closed_rectangle_subset hab hcd
    (isOpen_analyticAt ℂ A) (fun z hz => hA z hz)
  have hdiff : DifferentiableOn ℂ A (Icc (a - ε) (b + ε) ×ℂ Icc (c - ε) (d + ε)) :=
    fun z hz => (hsub hz : AnalyticAt ℂ A z).differentiableAt.differentiableWithinAt
  have hcompact : IsCompact (Icc (a - ε) (b + ε) ×ℂ Icc (c - ε) (d + ε)) :=
    isCompact_Icc.reProdIm isCompact_Icc
  obtain ⟨K, hK⟩ := hcompact.exists_bound_of_continuousOn hdiff.continuousOn
  have hopen_sub : Ioo (a - ε) (b + ε) ×ℂ Ioo (c - ε) (d + ε) ⊆
      Icc (a - ε) (b + ε) ×ℂ Icc (c - ε) (d + ε) :=
    fun _ hz => ⟨Ioo_subset_Icc_self hz.1, Ioo_subset_Icc_self hz.2⟩
  have hbase : z₀ ∈ Ioo (a - ε) (b + ε) ×ℂ Ioo (c - ε) (d + ε) :=
    ⟨⟨(sub_lt_self _ hε).trans_le hz₀.1.1, hz₀.1.2.trans_lt (lt_add_of_pos_right _ hε)⟩,
      ⟨(sub_lt_self _ hε).trans_le hz₀.2.1, hz₀.2.2.trans_lt (lt_add_of_pos_right _ hε)⟩⟩
  obtain ⟨Y, hYbase, hYana, hYderiv⟩ := exists_holomorphic_linear_ode_on_rectangle
    (hdiff.mono hopen_sub) (fun z hz => hK z (hopen_sub hz)) hbase v
  exact ⟨ε, Y, hε, hYbase, hYana, hYderiv⟩

end NLW
