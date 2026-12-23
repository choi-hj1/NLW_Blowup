module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Trigonometric

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Radial coordinates

The rescaled radial coordinate and slope ratio from Section 3.2, together with their derivatives in
`ξ` (`ρ` in the paper) and the expression for the hyperbolic cotangent.
-/

public section

namespace NLW

/-- The rescaled exponential radial coordinate. -/
@[expose] noncomputable def radialKappa (α L ξ : ℝ) : ℝ :=
  Real.exp (-2 * ξ) / (α * L)

/-- The slope deficit divided by the radial scale `α * κ`. -/
@[expose] noncomputable def radialRatio (α L : ℝ) (v : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  (1 - v ξ) / (α * radialKappa α L ξ)

/-- Positive parameters give a positive radial coordinate at every `ξ`. -/
theorem radial_kappa_pos {α L ξ : ℝ} (hα : 0 < α) (hL : 0 < L) :
    0 < radialKappa α L ξ :=
  div_pos (Real.exp_pos _) (mul_pos hα hL)

/-- The radial ratio is positive when the slope is less than one. -/
theorem radial_ratio_pos {α L ξ : ℝ} {v : ℝ → ℝ}
    (hα : 0 < α) (hL : 0 < L) (hv : v ξ < 1) :
    0 < radialRatio α L v ξ :=
  div_pos (sub_pos.mpr hv) (mul_pos hα (radial_kappa_pos hα hL))

/-- Multiplying the radial coordinate by its scale recovers the exponential. -/
theorem mul_radial_kappa_eq_exp {α L ξ : ℝ} (hα : α ≠ 0) (hL : L ≠ 0) :
    α * L * radialKappa α L ξ = Real.exp (-2 * ξ) :=
  mul_div_cancel₀ _ (mul_ne_zero hα hL)

/-- The radial coordinate has derivative `-2 * κ` with respect to `ξ`. -/
theorem hasDerivAt_radial_kappa (α L ξ : ℝ) :
    HasDerivAt (radialKappa α L) (-2 * radialKappa α L ξ) ξ := by
  have h := ((Real.hasDerivAt_exp (-2 * ξ)).comp ξ
    (hasDerivAt_const_mul (x := ξ) (-2 : ℝ))).div_const (α * L)
  change HasDerivAt (radialKappa α L) (Real.exp (-2 * ξ) * (-2) / (α * L)) ξ at h
  rw [mul_comm (Real.exp (-2 * ξ)), mul_div_assoc] at h
  exact h

/-- The radial ratio has derivative `2 * R - v' / (α * κ)` with respect to `ξ`. -/
theorem hasDerivAt_radial_ratio {α L ξ d : ℝ} {v : ℝ → ℝ}
    (hα : 0 < α) (hL : 0 < L) (hv : HasDerivAt v d ξ) :
    HasDerivAt (radialRatio α L v)
      (2 * radialRatio α L v ξ - d / (α * radialKappa α L ξ)) ξ := by
  have hden : α * radialKappa α L ξ ≠ 0 := (mul_pos hα (radial_kappa_pos hα hL)).ne'
  have h := (hv.const_sub 1).fun_div ((hasDerivAt_radial_kappa α L ξ).const_mul α) hden
  refine h.congr_deriv ?_
  simp only [radialRatio]
  rw [show α * (-2 * radialKappa α L ξ) = -2 * (α * radialKappa α L ξ) by ring]
  generalize α * radialKappa α L ξ = q at hden ⊢
  field_simp [hden]
  ring

/-- At positive radius, the exponential factor `α * L * κ` is strictly less than one. -/
theorem mul_radial_kappa_lt_one {α L ξ : ℝ} (hα : 0 < α) (hL : 0 < L) (hξ : 0 < ξ) :
    α * L * radialKappa α L ξ < 1 := by
  rw [mul_radial_kappa_eq_exp hα.ne' hL.ne']
  exact Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (by norm_num) hξ)

/-- The hyperbolic cotangent expressed in the rescaled radial coordinate. -/
theorem cosh_div_sinh_eq_radial_kappa {α L ξ : ℝ}
    (hα : 0 < α) (hL : 0 < L) (hξ : 0 < ξ) :
    Real.cosh ξ / Real.sinh ξ =
      (1 + α * L * radialKappa α L ξ) / (1 - α * L * radialKappa α L ξ) := by
  have hsinh : 0 < Real.sinh ξ := by
    rw [Real.sinh_eq]
    exact div_pos (sub_pos.mpr (Real.exp_lt_exp.mpr (neg_lt_self hξ))) two_pos
  have hden := (sub_pos.mpr (mul_radial_kappa_lt_one hα hL hξ)).ne'
  apply (div_eq_div_iff hsinh.ne' hden).2
  rw [mul_radial_kappa_eq_exp hα.ne' hL.ne', Real.cosh_eq, Real.sinh_eq]
  have hmul : Real.exp ξ * Real.exp (-2 * ξ) = Real.exp (-ξ) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [mul_comm (1 + Real.exp (-2 * ξ))]
  simp only [div_mul_eq_mul_div, mul_sub, mul_add, add_mul, sub_mul, mul_one, hmul]
  ring

end NLW
