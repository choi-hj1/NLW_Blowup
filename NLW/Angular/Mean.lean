module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp

/-! # The mean in two angular phase variables -/

public section

open MeasureTheory Set
open scoped BigOperators Interval

namespace NLW

/-- The normalized average over a full period of each angular variable. -/
@[expose] noncomputable def angularMean (f : ℝ × ℝ → ℝ) : ℝ :=
  (∫ x in 0..(2 * Real.pi), ∫ y in 0..(2 * Real.pi), f (x, y)) / (2 * Real.pi) ^ 2

/-- The phase with integer frequency vector and a real phase shift. -/
@[expose] noncomputable def angularPhase (u : ℤ × ℤ) (φ : ℝ) (θ : ℝ × ℝ) : ℝ :=
  (u.1 : ℝ) * θ.1 + (u.2 : ℝ) * θ.2 + φ

@[simp]
theorem angularPhase_zero (φ : ℝ) (θ : ℝ × ℝ) : angularPhase 0 φ θ = φ := by
  simp [angularPhase]

theorem continuous_angularPhase (u : ℤ × ℤ) (φ : ℝ) : Continuous (angularPhase u φ) := by
  unfold angularPhase
  fun_prop

private theorem continuous_inner_angular_integral {f : ℝ × ℝ → ℝ} (hf : Continuous f) :
    Continuous (fun x => ∫ y in (0 : ℝ)..(2 * Real.pi), f (x, y)) := by
  simpa only [intervalIntegral.integral_of_le (mul_nonneg zero_le_two Real.pi_pos.le),
    integral_Icc_eq_integral_Ioc] using
    continuous_parametric_integral_of_continuous (μ := volume) (f := fun x y => f (x, y))
      hf (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi))

private theorem intervalIntegrable_angular_slice {f : ℝ × ℝ → ℝ} (hf : Continuous f) (x : ℝ) :
    IntervalIntegrable (fun y => f (x, y)) volume 0 (2 * Real.pi) :=
  (hf.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _

@[simp]
theorem angularMean_const (c : ℝ) : angularMean (fun _ => c) = c := by
  simp only [angularMean, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  field_simp [Real.pi_ne_zero]

theorem angularMean_add {f g : ℝ × ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    angularMean (fun θ => f θ + g θ) = angularMean f + angularMean g := by
  simp_rw [angularMean,
    fun x => intervalIntegral.integral_add (intervalIntegrable_angular_slice hf x)
      (intervalIntegrable_angular_slice hg x)]
  rw [intervalIntegral.integral_add ((continuous_inner_angular_integral hf).intervalIntegrable _ _)
    ((continuous_inner_angular_integral hg).intervalIntegrable _ _), add_div]

theorem angularMean_sub {f g : ℝ × ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    angularMean (fun θ => f θ - g θ) = angularMean f - angularMean g := by
  simp_rw [angularMean,
    fun x => intervalIntegral.integral_sub (intervalIntegrable_angular_slice hf x)
      (intervalIntegrable_angular_slice hg x)]
  rw [intervalIntegral.integral_sub ((continuous_inner_angular_integral hf).intervalIntegrable _ _)
    ((continuous_inner_angular_integral hg).intervalIntegrable _ _), sub_div]

theorem angularMean_const_mul (c : ℝ) (f : ℝ × ℝ → ℝ) :
    angularMean (fun θ => c * f θ) = c * angularMean f := by
  simp_rw [angularMean, intervalIntegral.integral_const_mul, mul_div_assoc]

theorem angularMean_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ × ℝ → ℝ}
    (hf : ∀ i ∈ s, Continuous (f i)) :
    angularMean (fun θ => ∑ i ∈ s, f i θ) = ∑ i ∈ s, angularMean (f i) := by
  simp_rw [angularMean, fun x => intervalIntegral.integral_finsetSum
      (fun i hi => intervalIntegrable_angular_slice (hf i hi) x),
    intervalIntegral.integral_finsetSum
      (fun i hi => (continuous_inner_angular_integral (hf i hi)).intervalIntegrable _ _)]
  rw [Finset.sum_div]

end NLW
