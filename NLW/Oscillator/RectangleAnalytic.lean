module

public import NLW.Oscillator.RectanglePaths
public import Mathlib.Analysis.Analytic.Basic

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Tactic.Ring
import NLW.Oscillator.ComplexLinear

/-! # Holomorphic oscillator generators on rectangles -/

public section

open Complex Set

namespace NLW

open ContinuousLinearMap

private theorem rectangleGenerator_eq_affine (u : ℝ) (v : ℂ) :
    rectangleGenerator u v = rectangleGenerator u 0 +
      (-(v / (u : ℂ))) • ((0 : (ℂ × ℂ) →L[ℂ] ℂ).prod (fst ℂ ℂ ℂ)) := by
  apply ContinuousLinearMap.ext
  intro w
  simp only [rectangleGenerator_apply, add_apply, smul_apply, ContinuousLinearMap.prod_apply,
    zero_apply, coe_fst', Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk, zero_div, add_zero, mul_zero]
  exact Prod.ext rfl (by ring)

/-- Where the potential is holomorphic, the oscillator generator is holomorphic
as a function into the space of continuous complex-linear operators. -/
theorem analyticOnNhd_rectangleGenerator {s : Set ℂ} {V : ℂ → ℂ} (u : ℝ)
    (hV : AnalyticOnNhd ℂ V s) :
    AnalyticOnNhd ℂ (fun z => rectangleGenerator u (V z)) s := by
  rw [show (fun z => rectangleGenerator u (V z)) = _ from
    funext (fun z => rectangleGenerator_eq_affine u (V z))]
  simp only [div_eq_mul_inv]
  exact analyticOnNhd_const.add ((hV.mul analyticOnNhd_const).neg.smul analyticOnNhd_const)

/-- Continuity of the potential on a set gives operator-norm continuity of the
oscillator generator there, including on the boundary of a closed rectangle. -/
theorem continuousOn_rectangleGenerator {s : Set ℂ} {V : ℂ → ℂ} (u : ℝ)
    (hV : ContinuousOn V s) :
    ContinuousOn (fun z => rectangleGenerator u (V z)) s := by
  rw [show (fun z => rectangleGenerator u (V z)) = _ from
    funext (fun z => rectangleGenerator_eq_affine u (V z))]
  exact continuousOn_const.add ((hV.div_const (u : ℂ)).neg.smul continuousOn_const)

/-- On a closed rectangle a continuous potential has a uniform norm bound `M`,
which yields the operator norm bound `u + M / u` for a positive frequency. -/
theorem exists_norm_rectangleGenerator_le_on_closed_rectangle {a b c d u : ℝ}
    {V : ℂ → ℂ} (hu : 0 < u) (hV : ContinuousOn V (Icc a b ×ℂ Icc c d)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z ∈ Icc a b ×ℂ Icc c d,
      ‖V z‖ ≤ M ∧ ‖rectangleGenerator u (V z)‖ ≤ u + M / u := by
  have hcompact : IsCompact (Icc a b ×ℂ Icc c d) := isCompact_Icc.reProdIm isCompact_Icc
  obtain ⟨M, hM⟩ := hcompact.exists_bound_of_continuousOn hV
  refine ⟨max 0 M, le_max_left _ _, fun z hz => ?_⟩
  have hzM : ‖V z‖ ≤ max 0 M := (hM z hz).trans (le_max_right _ _)
  exact ⟨hzM, (norm_rectangleGenerator_le hu _).trans
    (add_le_add_right (div_le_div_of_nonneg_right hzM hu.le) u)⟩

/-- Any prescribed state at the upper-left corner of the rectangle
`[-T,T] × [0,h]` extends to a holomorphic oscillator solution on an open
rectangle containing it. The complex derivative equation holds throughout the
larger rectangle, including at all points of the original boundary. -/
theorem exists_holomorphic_rectangle_ode_top_left {T h : ℝ} {V : ℂ → ℂ}
    (hT : 0 < T) (hh : 0 < h) (u : ℝ)
    (hV : AnalyticOnNhd ℂ V (Icc (-T) T ×ℂ Icc 0 h)) (w : ℂ × ℂ) :
    ∃ (ε : ℝ) (Y : ℂ → ℂ × ℂ), 0 < ε ∧
      Y (-(T : ℂ) + (h : ℂ) * I) = w ∧
      AnalyticOnNhd ℂ Y (Ioo (-T - ε) (T + ε) ×ℂ Ioo (-ε) (h + ε)) ∧
      ∀ z ∈ Ioo (-T - ε) (T + ε) ×ℂ Ioo (-ε) (h + ε),
        HasDerivAt Y (rectangleGenerator u (V z) (Y z)) z := by
  have hleft : -T ≤ T := (neg_nonpos.mpr hT.le).trans hT.le
  have hz₀ : -(T : ℂ) + (h : ℂ) * I ∈ Icc (-T) T ×ℂ Icc 0 h := by
    simpa only [mem_reProdIm, add_re, add_im, neg_re, neg_im, ofReal_re, ofReal_im,
      mul_I_re, mul_I_im, neg_zero, add_zero, zero_add] using
      (show -T ∈ Icc (-T) T ∧ h ∈ Icc 0 h from ⟨⟨le_rfl, hleft⟩, ⟨hh.le, le_rfl⟩⟩)
  simpa only [zero_sub] using
    exists_holomorphic_linear_ode_near_closed_rectangle
      (analyticOnNhd_rectangleGenerator u hV) hz₀ w

end NLW
