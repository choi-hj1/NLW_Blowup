module

public import NLW.Radial.PrincipalSmallExp

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Rotations in the coordinate planes and exponential coordinates

Appendix B.1. The rotation in the plane `(k, k + 1)` is the exponential of a multiple of the basis
vector `e_{k+2}`. It conjugates the rotation with vector `v` to the rotation with the rotated
vector. No average is treated here. That the average over a rotation invariant law of `v`
(`SmallRotationLaw`) commutes with the three scaled rotations is proved downstream in
`NLW.Radial.PrincipalSmallRotation`.
-/

public section

open MeasureTheory Set
open scoped ContDiff InnerProductSpace

namespace NLW

/-- The rotations in the coordinate planes preserve the cross product. -/
theorem smallCross_rotPlane (k : Fin 3) (s : ℝ) (v z : Space) :
    rotPlane k (k + 1) (smallPlane_ne k) s (smallCross v z) =
      smallCross (rotPlane k (k + 1) (smallPlane_ne k) s v)
        (rotPlane k (k + 1) (smallPlane_ne k) s z) := by
  have h := Real.sin_sq_add_cos_sq s
  ext i
  simp only [smallCross_apply, rot_plane_apply]
  fin_cases k <;> fin_cases i <;> simp <;> first
    | ring1
    | linear_combination (-(v 0 * z 1 - v 1 * z 0)) * h
    | linear_combination (-(v 1 * z 2 - v 2 * z 1)) * h
    | linear_combination (-(v 2 * z 0 - v 0 * z 2)) * h

/-- Two curves with the same derivative along the field `z ↦ w × z` and the same
initial value agree. -/
private theorem exp_unique {w : Space} {γ : ℝ → Space}
    (hγ : ∀ t, HasDerivAt γ (smallCross w (γ t)) t) (t : ℝ) : γ t = smallExp (t • w) (γ 0) := by
  let f : ℝ → ℝ := fun t => ‖γ t - smallExp (t • w) (γ 0)‖ ^ 2
  have hf (t : ℝ) : HasDerivAt f 0 t := by
    have h : HasDerivAt (fun t => γ t - smallExp (t • w) (γ 0))
        (smallCross w (γ t) - smallCross w (smallExp (t • w) (γ 0))) t :=
      (hγ t).sub (hasDerivAt_smallExp w (γ 0) t)
    refine h.norm_sq.congr_deriv ?_
    change 2 * ⟪γ t - smallExp (t • w) (γ 0), smallCross w (γ t) -
      smallCross w (smallExp (t • w) (γ 0))⟫_ℝ = 0
    rw [← map_sub, inner_smallCross_self, mul_zero]
  have h : f t = f 0 :=
    is_const_of_deriv_eq_zero (fun t => (hf t).differentiableAt) (fun t => (hf t).deriv) t 0
  have h₀ : f 0 = 0 := by
    change ‖γ 0 - smallExp ((0 : ℝ) • w) (γ 0)‖ ^ 2 = 0
    rw [zero_smul, smallExp_zero, sub_self, norm_zero, zero_pow two_ne_zero]
  exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (h.trans h₀)))

/-- A rotation in a coordinate plane conjugates the rotation with vector `v` to
the rotation with the rotated vector. -/
theorem rotPlane_smallExp (k : Fin 3) (s : ℝ) (v z : Space) :
    rotPlane k (k + 1) (smallPlane_ne k) s (smallExp v z) =
      smallExp (rotPlane k (k + 1) (smallPlane_ne k) s v)
        (rotPlane k (k + 1) (smallPlane_ne k) s z) := by
  let R := rotPlane k (k + 1) (smallPlane_ne k) s
  have hγ (t : ℝ) : HasDerivAt (fun t : ℝ => R (smallExp (t • v) z))
      (smallCross (R v) (R (smallExp (t • v) z))) t := by
    rw [← smallCross_rotPlane]
    exact R.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_smallExp v z t)
  have h := exp_unique hγ 1
  simpa only [one_smul, zero_smul, smallExp_zero] using h

/-- The rotation in the plane `(k, k + 1)` in exponential coordinates. -/
theorem rotPlane_eq_smallExp (k : Fin 3) (s : ℝ) (z : Space) :
    rotPlane k (k + 1) (smallPlane_ne k) s z =
      smallExp (s • EuclideanSpace.basisFun (Fin 3) ℝ (k + 2)) z := by
  have hγ (t : ℝ) : HasDerivAt (fun t : ℝ => rotPlane k (k + 1) (smallPlane_ne k) t z)
      (smallCross (EuclideanSpace.basisFun (Fin 3) ℝ (k + 2))
        (rotPlane k (k + 1) (smallPlane_ne k) t z)) t := by
    refine (hasDerivAt_rot_plane k (k + 1) (smallPlane_ne k) t z).congr_deriv ?_
    generalize rotPlane k (k + 1) (smallPlane_ne k) t z = w
    ext i
    rw [smallCross_apply]
    fin_cases k <;> fin_cases i <;> simp [EuclideanSpace.basisFun_apply]
  have h := exp_unique hγ s
  rwa [rot_plane_zero_apply] at h

/-- The flow of the scaled rotation in the plane `(k, k + 1)` in exponential
coordinates. -/
theorem smallRotationFlow_map (S : ℝ) (k : Fin 3) (t : ℝ) (y : UnitSphere) :
    (smallRotationFlow S k).map t y =
      (smallExpFlow S (EuclideanSpace.basisFun (Fin 3) ℝ (k + 2))).map t y :=
  Subtype.ext (rotPlane_eq_smallExp k (S⁻¹ * t) y)

/-- The scaled rotations conjugate the flow with vector `v` to the flow with the
rotated vector. -/
theorem smallRotationFlow_smallExpFlow (S : ℝ) (k : Fin 3) (v : Space) (s t : ℝ)
    (y : UnitSphere) : (smallRotationFlow S k).map s ((smallExpFlow S v).map t y) =
      (smallExpFlow S (rotPlane k (k + 1) (smallPlane_ne k) (S⁻¹ * s) v)).map t
        ((smallRotationFlow S k).map s y) := by
  apply Subtype.ext
  change rotPlane k (k + 1) (smallPlane_ne k) (S⁻¹ * s) (smallExp ((S⁻¹ * t) • v) y) =
    smallExp ((S⁻¹ * t) • rotPlane k (k + 1) (smallPlane_ne k) (S⁻¹ * s) v)
      (rotPlane k (k + 1) (smallPlane_ne k) (S⁻¹ * s) y)
  rw [rotPlane_smallExp, map_smul]

end NLW
