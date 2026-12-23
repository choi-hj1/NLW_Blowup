module

public import NLW.Radial.Sinhc
public import Mathlib.Analysis.Calculus.Deriv.Mul

import Mathlib.Tactic.Ring

/-! # Recovering the original radial equation -/

public section

namespace NLW

/-- The product rule for the radial slope `v x = x * V x`. -/
theorem deriv_radial_slope {V : ℝ → ℝ} {x : ℝ} (hV : DifferentiableAt ℝ V x) :
    deriv (fun t : ℝ ↦ t * V t) x = V x + x * deriv V x := by
  simpa only [one_mul] using ((hasDerivAt_id' x).fun_mul hV.hasDerivAt).deriv

/-- Away from the origin and for `|x * V x| < 1`, the cleared equation for `V`
implies the original radial ODE for `v x = x * V x`. -/
theorem radial_ode_of_regularized {V : ℝ → ℝ} {x α : ℝ} (hx : x ≠ 0)
    (hV : DifferentiableAt ℝ V x) (hv : |x * V x| < 1)
    (hODE : let D := x * deriv V x + 3 * V x
      (1 - (1 + 2 * α) * (x * V x)^2) * (D - 2 * V x) -
        2 * ((1 - α) - radialCoth x * V x) * (1 - (x * V x)^2) = 0) :
    let v := fun t : ℝ ↦ t * V t
    (1 - (1 + 2 * α) * (v x)^2) / (1 - (v x)^2) * deriv v x =
      2 * (1 - α) - 2 * v x * (Real.cosh x / Real.sinh x) := by
  have hden : 1 - (x * V x)^2 ≠ 0 :=
    (sub_pos.mpr ((sq_lt_one_iff_abs_lt_one _).mpr hv)).ne'
  have hD : x * deriv V x + 3 * V x - 2 * V x = deriv (fun t : ℝ ↦ t * V t) x := by
    rw [deriv_radial_slope hV]
    ring
  have hcoth : radialCoth x * V x = (x * V x) * (Real.cosh x / Real.sinh x) := by
    rw [radialCoth_eq_mul_cosh_div_sinh hx, mul_right_comm]
  dsimp only
  rw [div_mul_eq_mul_div, mul_assoc 2, ← hcoth, ← mul_sub]
  apply (div_eq_iff hden).2
  rw [← hD]
  exact sub_eq_zero.mp hODE

/-- Multiplication by the radial variable sends an even profile on `|x| < r`
to an odd slope on the same interval. -/
theorem radial_slope_odd_on {V : ℝ → ℝ} {r : ℝ}
    (hV : ∀ x : ℝ, |x| < r → V (-x) = V x) :
    let v := fun t : ℝ ↦ t * V t
    ∀ x : ℝ, |x| < r → v (-x) = -v x := by
  dsimp only
  intro x hx
  rw [hV x hx, neg_mul]

/-- At the origin, the derivative of the radial slope is the value of the profile. -/
theorem deriv_radial_slope_zero {V : ℝ → ℝ} (hV : DifferentiableAt ℝ V 0) :
    deriv (fun t : ℝ ↦ t * V t) 0 = V 0 := by
  rw [deriv_radial_slope hV, zero_mul, add_zero]

end NLW
