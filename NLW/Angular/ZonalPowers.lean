module

public import NLW.Angular.Moment
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Moments of the projection of a uniform point on the sphere -/

public section

open MeasureTheory
open scoped ContDiff

namespace NLW

private theorem integral_zonal_pow_one (u : Space) (hu : ‖u‖ = 1) :
    (∫ w : UnitSphere, inner ℝ u (w : Space) ∂sphereProb) = 0 := by
  have h := integral_zonal_laplacian_eq_zero (F := id) contDiff_id u hu
  simp only [deriv_id', deriv_const, mul_zero, mul_one, zero_sub, ← neg_mul] at h
  rw [integral_const_mul] at h
  exact (mul_eq_zero.mp h).resolve_left (by norm_num)

/-- The zonal Laplacian applied to a monomial relates its moment to that two orders below. -/
theorem integral_zonal_pow_recurrence (u : Space) (hu : ‖u‖ = 1) (n : ℕ) :
    ((n : ℝ) + 3) * (∫ w : UnitSphere, inner ℝ u (w : Space) ^ (n + 2) ∂sphereProb) =
      ((n : ℝ) + 1) * (∫ w : UnitSphere, inner ℝ u (w : Space) ^ n ∂sphereProb) := by
  let F := fun s : ℝ => s ^ (n + 2)
  have hF : ContDiff ℝ ∞ F := contDiff_id.pow _
  have hD : deriv F = fun s => ((n : ℝ) + 2) * s ^ (n + 1) := by
    funext s
    simp only [F, deriv_pow_field, Nat.cast_add, Nat.cast_ofNat, show n + 2 - 1 = n + 1 by omega]
  have hD₂ : deriv (deriv F) = fun s => (((n : ℝ) + 2) * ((n : ℝ) + 1)) * s ^ n := by
    funext s
    rw [hD, deriv_const_mul_field, deriv_pow_field]
    simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel, mul_assoc]
  have h := integral_zonal_laplacian_eq_zero hF u hu
  rw [hD₂, hD] at h
  have hpoly (s : ℝ) : (1 - s ^ 2) * (((n : ℝ) + 2) * ((n : ℝ) + 1) * s ^ n) -
        2 * s * (((n : ℝ) + 2) * s ^ (n + 1)) =
      (((n : ℝ) + 2) * ((n : ℝ) + 1)) * s ^ n -
        (((n : ℝ) + 2) * ((n : ℝ) + 3)) * s ^ (n + 2) := by
    rw [pow_succ s (n + 1), pow_succ s n]
    ring
  simp_rw [hpoly] at h
  let _ : CompactSpace UnitSphere := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space) 1)
  have hi (k : ℕ) : Integrable (fun w : UnitSphere => inner ℝ u (w : Space) ^ k) sphereProb :=
    (((innerSL ℝ u).continuous.comp continuous_subtypeVal).pow k)
      |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [integral_sub ((hi n).const_mul _) ((hi (n + 2)).const_mul _),
    integral_const_mul, integral_const_mul] at h
  apply mul_left_cancel₀ (show (n : ℝ) + 2 ≠ 0 by positivity)
  linear_combination -h

/-- The moments of Euclidean projection onto any unit axis agree with the
moments of the uniform probability measure on `[-1, 1]`. -/
theorem integral_zonal_pow (u : Space) (hu : ‖u‖ = 1) (n : ℕ) :
    (∫ w : UnitSphere, inner ℝ u (w : Space) ^ n ∂sphereProb) =
      (1 - (-1 : ℝ) ^ (n + 1)) / (2 * ((n : ℝ) + 1)) := by
  let M (k : ℕ) := ∫ w : UnitSphere, inner ℝ u (w : Space) ^ k ∂sphereProb
  have hrec (k : ℕ) : ((k : ℝ) + 3) * M (k + 2) = ((k : ℝ) + 1) * M k :=
    integral_zonal_pow_recurrence u hu k
  have hWeighted (k : ℕ) : 2 * ((k : ℝ) + 1) * M k = 1 - (-1 : ℝ) ^ (k + 1) := by
    induction k using Nat.twoStepInduction with
    | zero => norm_num [M]
    | one =>
      have h : M 1 = 0 := by simpa only [M, pow_one] using integral_zonal_pow_one u hu
      norm_num [h]
    | more k ih _ =>
      push_cast
      rw [show (k : ℝ) + 2 + 1 = (k : ℝ) + 3 by ring, mul_assoc, hrec, ← mul_assoc, ih]
      have hp : (-1 : ℝ) ^ (k + 2 + 1) = (-1 : ℝ) ^ (k + 1) := by
        rw [show k + 2 + 1 = (k + 1) + 2 by omega, pow_add]
        norm_num
      rw [hp]
  apply (eq_div_iff (show 2 * ((n : ℝ) + 1) ≠ 0 by positivity)).mpr
  rw [mul_comm]
  exact hWeighted n

end NLW
