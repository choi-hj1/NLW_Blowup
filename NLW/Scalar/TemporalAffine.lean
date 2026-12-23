module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Squared norms and slope bounds for affine functions on time intervals -/

public section

open MeasureTheory Set
open scoped RealInnerProductSpace

namespace NLW

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The squared norm of an affine function integrates to its constant and linear contributions
when the affine function is centered at the midpoint of the interval. -/
theorem integral_norm_sq_affine_midpoint (a b : ℝ) (A B : E) :
    (∫ t in a..b, ‖A + (t - (a + b) / 2) • B‖ ^ 2) =
      (b - a) * ‖A‖ ^ 2 + (b - a) ^ 3 / 12 * ‖B‖ ^ 2 := by
  let c := (a + b) / 2
  have hlinear : (∫ t in a..b, t - c) = 0 := by
    rw [intervalIntegral.integral_comp_sub_right (f := fun t : ℝ ↦ t), integral_id]
    dsimp [c]
    ring
  have hquadratic : (∫ t in a..b, (t - c) ^ 2) = (b - a) ^ 3 / 12 := by
    rw [intervalIntegral.integral_comp_sub_right (f := fun t : ℝ ↦ t ^ 2), integral_pow]
    dsimp [c]
    ring
  have hconst : IntervalIntegrable (fun _ : ℝ ↦ ‖A‖ ^ 2) volume a b :=
    continuous_const.intervalIntegrable _ _
  have hsub : Continuous (fun t : ℝ ↦ t - c) := continuous_id.sub continuous_const
  have hcross : IntervalIntegrable (fun t : ℝ ↦ (t - c) * (2 * ⟪A, B⟫)) volume a b :=
    (hsub.mul continuous_const).intervalIntegrable _ _
  have hsquare : IntervalIntegrable (fun t : ℝ ↦ (t - c) ^ 2 * ‖B‖ ^ 2) volume a b :=
    ((hsub.pow 2).mul continuous_const).intervalIntegrable _ _
  calc
    (∫ t in a..b, ‖A + (t - c) • B‖ ^ 2) =
        ∫ t in a..b, ‖A‖ ^ 2 + (t - c) * (2 * ⟪A, B⟫) + (t - c) ^ 2 * ‖B‖ ^ 2 := by
      apply intervalIntegral.integral_congr
      intro t _
      dsimp only
      rw [norm_add_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      ring
    _ = (b - a) * ‖A‖ ^ 2 + (b - a) ^ 3 / 12 * ‖B‖ ^ 2 := by
      rw [intervalIntegral.integral_add (hconst.add hcross) hsquare,
        intervalIntegral.integral_add hconst hcross, intervalIntegral.integral_const,
        intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const,
        hlinear, hquadratic, zero_mul, add_zero, smul_eq_mul]

omit [InnerProductSpace ℝ E] in
private theorem lpNorm_two_sq_eq_intervalIntegral {a b : ℝ} (hab : a ≤ b) {f : ℝ → E}
    (hf : Continuous f) :
    lpNorm f 2 (volume.restrict (Ioc a b)) ^ 2 = ∫ t in a..b, ‖f t‖ ^ 2 := by
  have hnorm : lpNorm f 2 (volume.restrict (Ioc a b)) =
      Real.sqrt (∫ t in Ioc a b, ‖f t‖ ^ 2) := by
    rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num)
      hf.aestronglyMeasurable, Real.sqrt_eq_rpow]
    norm_num [Real.rpow_two]
  rw [hnorm, intervalIntegral.integral_of_le hab]
  exact Real.sq_sqrt (integral_nonneg fun t ↦ sq_nonneg ‖f t‖)

/-- The interval length times the L² norm of the constant slope is at most four times the
L² norm of the midpoint-centered affine function. -/
theorem sub_mul_lpNorm_const_le_four_mul_lpNorm_affine_midpoint {a b : ℝ} (hab : a ≤ b)
    (A B : E) :
    (b - a) * lpNorm (fun _ : ℝ ↦ B) 2 (volume.restrict (Ioc a b)) ≤
      4 * lpNorm (fun t ↦ A + (t - (a + b) / 2) • B) 2 (volume.restrict (Ioc a b)) := by
  have haffine : Continuous (fun t : ℝ ↦ A + (t - (a + b) / 2) • B) :=
    continuous_const.add ((continuous_id.sub continuous_const).smul continuous_const)
  apply (sq_le_sq₀ (mul_nonneg (sub_nonneg.mpr hab) lpNorm_nonneg)
    (mul_nonneg (by norm_num) lpNorm_nonneg)).mp
  rw [mul_pow, mul_pow, lpNorm_two_sq_eq_intervalIntegral hab continuous_const,
    lpNorm_two_sq_eq_intervalIntegral hab haffine, intervalIntegral.integral_const, smul_eq_mul,
    integral_norm_sq_affine_midpoint]
  calc
    (b - a) ^ 2 * ((b - a) * ‖B‖ ^ 2) = 12 * ((b - a) ^ 3 / 12 * ‖B‖ ^ 2) := by ring
    _ ≤ 4 ^ 2 * ((b - a) ^ 3 / 12 * ‖B‖ ^ 2) :=
      mul_le_mul_of_nonneg_right (by norm_num)
        (mul_nonneg (div_nonneg (pow_nonneg (sub_nonneg.mpr hab) _) (by norm_num))
          (sq_nonneg _))
    _ ≤ 4 ^ 2 * ((b - a) * ‖A‖ ^ 2 + (b - a) ^ 3 / 12 * ‖B‖ ^ 2) :=
      mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_left (mul_nonneg (sub_nonneg.mpr hab) (sq_nonneg _)))
        (by norm_num)

/-- The same slope bound holds when the affine function is written relative to any origin. -/
theorem sub_mul_lpNorm_const_le_four_mul_lpNorm_affine {a b : ℝ} (hab : a ≤ b)
    (A B : E) (c : ℝ) :
    (b - a) * lpNorm (fun _ : ℝ ↦ B) 2 (volume.restrict (Ioc a b)) ≤
      4 * lpNorm (fun t ↦ A + (t - c) • B) 2 (volume.restrict (Ioc a b)) := by
  have hcenter : (fun t : ℝ ↦ A + (t - c) • B) =
      fun t ↦ (A + ((a + b) / 2 - c) • B) + (t - (a + b) / 2) • B := by
    funext t
    rw [add_assoc, ← add_smul, show (a + b) / 2 - c + (t - (a + b) / 2) = t - c by ring]
  rw [hcenter]
  exact sub_mul_lpNorm_const_le_four_mul_lpNorm_affine_midpoint hab
    (A + ((a + b) / 2 - c) • B) B

end NLW
