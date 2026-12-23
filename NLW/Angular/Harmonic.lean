module

public import NLW.Angular.Mean

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Means of integer angular harmonics -/

public section

open scoped Interval

namespace NLW

private theorem intervalIntegral_int_frequency_eq_zero {g F : ℝ → ℝ}
    (hg : Continuous g) (hF : ∀ x, HasDerivAt F (g x) x)
    (hperiod : ∀ (x : ℝ) (k : ℤ), F (x + k * (2 * Real.pi)) = F x)
    (k : ℤ) (hk : k ≠ 0) (φ : ℝ) :
    (∫ x in (0 : ℝ)..(2 * Real.pi), g ((k : ℝ) * x + φ)) = 0 := by
  have hkR : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
  have hlinear (x : ℝ) : HasDerivAt (fun t => (k : ℝ) * t + φ) (k : ℝ) x := by
    simpa only [mul_one] using ((hasDerivAt_id' x).const_mul (k : ℝ)).add_const φ
  have hprimitive (x : ℝ) :
      HasDerivAt (fun t => F ((k : ℝ) * t + φ) / (k : ℝ)) (g ((k : ℝ) * x + φ)) x := by
    have h := (HasDerivAt.comp x (hF ((k : ℝ) * x + φ)) (hlinear x)).div_const (k : ℝ)
    simpa only [Function.comp_apply, mul_div_cancel_right₀ _ hkR] using h
  have hcontinuous : Continuous (fun x => g ((k : ℝ) * x + φ)) :=
    hg.comp ((continuous_const.mul continuous_id).add continuous_const)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hprimitive x)
    (hcontinuous.intervalIntegrable _ _)]
  simp only [add_comm ((k : ℝ) * (2 * Real.pi)) φ, hperiod, mul_zero, zero_add, sub_self]

private theorem angularMean_eq_of_int_frequency_zero {g : ℝ → ℝ}
    (h : ∀ k : ℤ, k ≠ 0 → ∀ φ : ℝ, (∫ x in (0 : ℝ)..(2 * Real.pi), g ((k : ℝ) * x + φ)) = 0)
    (u : ℤ × ℤ) (φ : ℝ) :
    angularMean (fun θ => g (angularPhase u φ θ)) = if u = 0 then g φ else 0 := by
  by_cases hu : u = 0
  · subst u
    simp
  rw [ite_eq_right hu]
  by_cases hu₂ : u.2 = 0
  · have hu₁ : u.1 ≠ 0 := fun h₁ => hu (Prod.ext h₁ hu₂)
    have hinner (x : ℝ) :
        (∫ y in (0 : ℝ)..(2 * Real.pi), g (angularPhase u φ (x, y))) =
          (2 * Real.pi) * g ((u.1 : ℝ) * x + φ) := by
      simp [angularPhase, hu₂, intervalIntegral.integral_const, smul_eq_mul]
    simp_rw [angularMean, hinner, intervalIntegral.integral_const_mul, h u.1 hu₁ φ, mul_zero, zero_div]
  · have hinner (x : ℝ) :
        (∫ y in (0 : ℝ)..(2 * Real.pi), g (angularPhase u φ (x, y))) = 0 := by
      have hphase (y : ℝ) : angularPhase u φ (x, y) = (u.2 : ℝ) * y + ((u.1 : ℝ) * x + φ) := by
        unfold angularPhase
        ring
      simpa only [hphase] using h u.2 hu₂ ((u.1 : ℝ) * x + φ)
    simp only [angularMean, hinner, intervalIntegral.integral_zero, zero_div]

/-- The mean of a sine mode vanishes unless both integer frequencies vanish. -/
theorem angularMean_sin (u : ℤ × ℤ) (φ : ℝ) :
    angularMean (fun θ => Real.sin (angularPhase u φ θ)) =
      if u = 0 then Real.sin φ else 0 :=
  angularMean_eq_of_int_frequency_zero (intervalIntegral_int_frequency_eq_zero Real.continuous_sin
    (F := fun x => -Real.cos x) (fun x => by simpa only [neg_neg] using (Real.hasDerivAt_cos x).fun_neg)
    (fun x k => by rw [Real.cos_add_int_mul_two_pi])) u φ

/-- The mean of a cosine mode vanishes unless both integer frequencies vanish. -/
theorem angularMean_cos (u : ℤ × ℤ) (φ : ℝ) :
    angularMean (fun θ => Real.cos (angularPhase u φ θ)) =
      if u = 0 then Real.cos φ else 0 :=
  angularMean_eq_of_int_frequency_zero (intervalIntegral_int_frequency_eq_zero Real.continuous_cos
    Real.hasDerivAt_sin Real.sin_add_int_mul_two_pi) u φ

end NLW
