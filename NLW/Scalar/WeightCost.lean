module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Scalar costs of the exponential weights -/

public section

open MeasureTheory Set

namespace NLW

/-- One exponential weight increment costs at most the scale to the power `-1/32`. -/
theorem exp_increment_le_rpow_scale {h δ a : ℝ} (hh : 0 < h) (hh₁ : h ≤ 1) :
    Real.exp ((δ / 32) * a) ≤ (h * Real.exp (-δ * a)) ^ (-(1 / 32) : ℝ) := by
  have hscale : h * Real.exp (-δ * a) ≤ Real.exp (-δ * a) :=
    mul_le_of_le_one_left (Real.exp_pos _).le hh₁
  calc
    Real.exp ((δ / 32) * a) = Real.exp (-δ * a) ^ (-(1 / 32) : ℝ) := by
      rw [← Real.exp_mul]
      congr 1
      ring
    _ ≤ _ := Real.rpow_le_rpow_of_nonpos (mul_pos hh (Real.exp_pos _)) hscale (by norm_num)

/-- The baseline weight times the scale to the power `180` is a single exponential. -/
theorem exp_mul_scale_pow_eq (h δ a : ℝ) :
    Real.exp (100 * δ * a) * (h * Real.exp (-δ * a)) ^ (180 : ℕ) =
      h ^ (180 : ℕ) * Real.exp (-(80 * δ) * a) := by
  rw [mul_pow, ← Real.exp_mul_natCast, ← mul_left_comm, ← Real.exp_add]
  push_cast
  congr 2
  ring

/-- The weighted scale to the power `180` has exponential decay of rate `80 * δ`. -/
theorem exp_mul_scale_pow_le (h δ a : ℝ) :
    Real.exp (100 * δ * a) * (h * Real.exp (-δ * a)) ^ (180 : ℕ) ≤
      h ^ (180 : ℕ) * Real.exp (-(80 * δ) * a) :=
  (exp_mul_scale_pow_eq h δ a).le

private theorem exp_mul_scale_pow_sq (h δ a : ℝ) :
    (Real.exp (100 * δ * a) * (h * Real.exp (-δ * a)) ^ (180 : ℕ)) ^ (2 : ℕ) =
      h ^ (360 : ℕ) * Real.exp (-(160 * δ) * a) := by
  rw [exp_mul_scale_pow_eq, mul_pow, ← pow_mul, ← Real.exp_mul_natCast]
  norm_num only [Nat.reduceMul, Nat.cast_ofNat]
  congr 2
  ring

/-- The square of the weighted scale is integrable on every late half-line. -/
theorem integrableOn_exp_mul_scale_pow_sq {h δ : ℝ} (hδ : 0 < δ) (A : ℝ) :
    IntegrableOn
      (fun a : ℝ ↦ (Real.exp (100 * δ * a) * (h * Real.exp (-δ * a)) ^ (180 : ℕ)) ^ (2 : ℕ))
      (Ioi A) := by
  have hrate : -(160 * δ) < 0 := neg_neg_of_pos (mul_pos (by norm_num) hδ)
  simp only [exp_mul_scale_pow_sq, IntegrableOn]
  exact (integrableOn_exp_mul_Ioi hrate A).integrable.const_mul (h ^ (360 : ℕ))

/-- The squared weighted scale has an explicit integral on a half-line. -/
theorem integral_exp_mul_scale_pow_sq_Ioi {h δ : ℝ} (hδ : 0 < δ) (A : ℝ) :
    (∫ a : ℝ in Ioi A,
      (Real.exp (100 * δ * a) * (h * Real.exp (-δ * a)) ^ (180 : ℕ)) ^ (2 : ℕ)) =
      h ^ (360 : ℕ) * (Real.exp (-(160 * δ) * A) / (160 * δ)) := by
  have hrate : -(160 * δ) < 0 := neg_neg_of_pos (mul_pos (by norm_num) hδ)
  simp_rw [exp_mul_scale_pow_sq, integral_const_mul, integral_exp_mul_Ioi hrate,
    div_neg, neg_div, neg_neg]

end NLW
