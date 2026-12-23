module

public import NLW.Statement
public import NLW.Radial.JoinedHighOrderCloseModel
import all NLW.Radial.JoinedHighOrderCloseModel
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # Contractions over the rotations and over a tangent frame of the sphere

Section 3.1, (3.5) and Section 5. The angular gradients and Hessians on the unit sphere are computed
with the three rotation fields `R_i y`, or with an orthonormal frame `e_1, e_2` orthogonal to `y`.
The contractions of two gradients, of a bilinear form with two gradients, and the trace have the
same values. The iterated rotations contain the first derivative in the direction `y`, which is the
second fundamental form of the sphere.
-/

public section

open Finset
open scoped BigOperators RealInnerProductSpace

namespace NLW

local notation "std" => EuclideanSpace.basisFun (Fin 3) ℝ

variable {y : Space} {e : OrthonormalBasis (Fin 3) ℝ Space}

/-- The part of the gradient of `f` tangent to the sphere, in the frame. -/
private noncomputable def tangent (e : OrthonormalBasis (Fin 3) ℝ Space) (f : Space →L[ℝ] ℝ) :
    Space := f (e 1) • e 1 + f (e 2) • e 2

private theorem apply_eq (f : Space →L[ℝ] ℝ) (x : Space) : f x = ∑ i, x i * f (std i) := by
  have h : x = ∑ i, x i • std i := by
    refine PiLp.ext fun j => ?_
    simp [Pi.single_apply]
  conv_lhs => rw [h]
  simp only [map_sum, map_smul, smul_eq_mul]

private theorem rotation_eq (k : Fin 3) (x : Space) :
    joinedRotation k x = x k • std (k + 1) - x (k + 1) • std k := rfl

private theorem rotation_coord (k i : Fin 3) (x : Space) : joinedRotation k x i =
    x k * (if i = k + 1 then 1 else 0) - x (k + 1) * (if i = k then 1 else 0) := by
  rw [rotation_eq]
  simp

private theorem apply_rotation (f : Space →L[ℝ] ℝ) (k : Fin 3) (x : Space) :
    f (joinedRotation k x) = x k * f (std (k + 1)) - x (k + 1) * f (std k) := by
  rw [rotation_eq, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

private theorem sum_basis (b : OrthonormalBasis (Fin 3) ℝ Space) (f : Space →L[ℝ] ℝ) (x : Space) :
    ⟪∑ a, f (b a) • b a, x⟫ = f x := by
  have h : f x = ∑ a, ⟪b a, x⟫ * f (b a) := by
    conv_lhs => rw [← b.sum_repr' x]
    simp only [map_sum, map_smul, smul_eq_mul]
  rw [h, sum_inner]
  exact sum_congr rfl fun a _ => by rw [real_inner_smul_left, mul_comm]

section Tangent

variable (he : e 0 = y)
include he

private theorem norm_coord : y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 = 1 := by
  have h : ‖y‖ ^ 2 = 1 := by rw [← he, e.norm_eq_one, one_pow]
  rwa [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three] at h

/-- The tangential gradient in the coordinates. -/
private theorem tangent_coord (f : Space →L[ℝ] ℝ) (i : Fin 3) :
    tangent e f i = f (std i) - f y * y i := by
  have h₁ : ∑ a, f (e a) • e a = ∑ i, f (std i) • std i :=
    ext_inner_right ℝ fun x => (sum_basis e f x).trans (sum_basis std f x).symm
  have h₂ : tangent e f = ∑ i, f (std i) • std i - f y • y := by
    rw [← h₁, Fin.sum_univ_three, he, tangent]
    abel
  rw [h₂]
  have h₃ (j : Fin 3) : (std j : Space) i = if i = j then 1 else 0 := by simp
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Fin.sum_univ_three, PiLp.add_apply, h₃]
  fin_cases i <;> simp [-EuclideanSpace.basisFun_apply]

/-- The gradient in the rotations is the gradient in the frame. -/
private theorem sum_rotation (f : Space →L[ℝ] ℝ) :
    ∑ i, f (joinedRotation i y) • joinedRotation i y = tangent e f := by
  have hy := norm_coord he
  refine PiLp.ext fun i => ?_
  rw [tangent_coord he, apply_eq f y]
  simp only [Fin.sum_univ_three, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, apply_rotation,
    rotation_coord]
  fin_cases i <;> simp [-EuclideanSpace.basisFun_apply]
  · linear_combination f (std 0) * hy
  · linear_combination f (std 1) * hy
  · linear_combination f (std 2) * hy

private theorem inner_tangent (f : Space →L[ℝ] ℝ) : ∑ i, y i * tangent e f i = 0 := by
  have hy := norm_coord he
  simp only [tangent_coord he, apply_eq f y, Fin.sum_univ_three]
  linear_combination -(y 0 * f (std 0) + y 1 * f (std 1) + y 2 * f (std 2)) * hy

/-- The contraction of two gradients. -/
theorem seedLinearized_sum_rotation_mul (f g : Space →L[ℝ] ℝ) :
    ∑ i, f (joinedRotation i y) * g (joinedRotation i y) = f (e 1) * g (e 1) + f (e 2) * g (e 2) := by
  have h := congrArg g (sum_rotation he f)
  simpa only [tangent, map_sum, map_add, map_smul, smul_eq_mul] using h

/-- The contraction of a bilinear form with two gradients. -/
theorem seedLinearized_sum_rotation_form (f g : Space →L[ℝ] ℝ) (B : Space →L[ℝ] Space →L[ℝ] ℝ) :
    ∑ i, ∑ j, f (joinedRotation i y) *
        (B (joinedRotation i y) (joinedRotation j y) * g (joinedRotation j y)) =
      f (e 1) * (B (e 1) (e 1) * g (e 1) + B (e 1) (e 2) * g (e 2)) +
        f (e 2) * (B (e 2) (e 1) * g (e 1) + B (e 2) (e 2) * g (e 2)) := by
  have h : ∑ i, ∑ j, f (joinedRotation i y) *
      (B (joinedRotation i y) (joinedRotation j y) * g (joinedRotation j y)) =
        B (∑ i, f (joinedRotation i y) • joinedRotation i y)
          (∑ j, g (joinedRotation j y) • joinedRotation j y) := by
    simp only [map_sum, map_smul, _root_.sum_apply, _root_.smul_apply,
      smul_eq_mul, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  rw [h, sum_rotation he, sum_rotation he]
  simp only [tangent, map_add, map_smul, _root_.add_apply,
    _root_.smul_apply, smul_eq_mul]
  ring

/-- The trace over the rotations. -/
theorem seedLinearized_sum_rotation_trace (B : Space →L[ℝ] Space →L[ℝ] ℝ) :
    ∑ i, B (joinedRotation i y) (joinedRotation i y) = B (e 1) (e 1) + B (e 2) (e 2) := by
  have h (x : Space) : B x x = ∑ j, (EuclideanSpace.proj j : Space →L[ℝ] ℝ) x * B (std j) x := by
    have h₁ := apply_eq ((ContinuousLinearMap.apply ℝ ℝ x).comp B) x
    exact h₁
  simp only [h]
  rw [sum_comm]
  simp only [seedLinearized_sum_rotation_mul he, sum_add_distrib]

/-- The contraction of the first derivative along the iterated rotations with two gradients. -/
theorem seedLinearized_sum_rotation_second (f g h : Space →L[ℝ] ℝ) :
    ∑ i, ∑ j, f (joinedRotation i y) *
        (h (joinedRotation j (joinedRotation i y)) * g (joinedRotation j y)) =
      -(f (e 1) * g (e 1) + f (e 2) * g (e 2)) * h y := by
  have hy := norm_coord he
  -- the rotation generated by the gradient of `g`
  have h₁ (w : Space) (hw : ∑ i, y i * w i = 0) :
      ∑ j, h (joinedRotation j w) * g (joinedRotation j y) = -(g w * h y) := by
    simp only [Fin.sum_univ_three] at hw
    rw [apply_eq g w, apply_eq h y]
    simp only [apply_rotation, Fin.sum_univ_three]
    simp only [Fin.isValue, zero_add, Fin.reduceAdd]
    linear_combination (h (std 0) * g (std 0) + h (std 1) * g (std 1) + h (std 2) * g (std 2)) * hw
  have h₂ : ∑ i, ∑ j, f (joinedRotation i y) *
      (h (joinedRotation j (joinedRotation i y)) * g (joinedRotation j y)) =
        ∑ j, h (joinedRotation j (∑ i, f (joinedRotation i y) • joinedRotation i y)) *
          g (joinedRotation j y) := by
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    simp only [map_sum, map_smul, smul_eq_mul, sum_mul]
    exact sum_congr rfl fun i _ => by ring
  rw [h₂, sum_rotation he, h₁ _ (inner_tangent he f)]
  simp only [tangent, map_add, map_smul, smul_eq_mul]
  ring

omit he in
/-- The trace of the iterated rotations. -/
theorem seedLinearized_sum_rotation_rotation (h : Space →L[ℝ] ℝ) :
    ∑ i, h (joinedRotation i (joinedRotation i y)) = -2 * h y := by
  rw [apply_eq h y]
  simp only [apply_rotation, rotation_coord, Fin.sum_univ_three]
  simp
  ring

end Tangent

end NLW
