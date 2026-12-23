module

public import NLW.Angular.Mean

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-! # Angular means of periodic functions along integer directions -/

public section

open scoped Interval

namespace NLW

/-- A nonzero integer rescaling and an arbitrary shift preserve the integral of a continuous
periodic function over one period. -/
theorem intervalIntegral_periodic_comp_int_mul_add {f : ℝ → ℝ} {T : ℝ}
    (hf : Continuous f) (hperiod : Function.Periodic f T) {k : ℤ} (hk : k ≠ 0) (φ : ℝ) :
    (∫ x in (0 : ℝ)..T, f ((k : ℝ) * x + φ)) = ∫ x in (0 : ℝ)..T, f x := by
  apply mul_left_cancel₀ (Int.cast_ne_zero.mpr hk : (k : ℝ) ≠ 0)
  calc
    (k : ℝ) * (∫ x in (0 : ℝ)..T, f ((k : ℝ) * x + φ)) =
        ∫ x in φ..φ + k • T, f x := by
      simpa only [smul_eq_mul, mul_zero, zero_add, zsmul_eq_mul, add_comm ((k : ℝ) * T) φ]
        using (intervalIntegral.smul_integral_comp_mul_add (a := 0) (b := T) f (k : ℝ) φ)
    _ = k • ∫ x in φ..φ + T, f x :=
      hperiod.intervalIntegral_add_zsmul_eq k φ (fun a b => hf.intervalIntegrable a b)
    _ = (k : ℝ) * ∫ x in (0 : ℝ)..T, f x := by
      rw [hperiod.intervalIntegral_add_eq φ 0, zero_add, zsmul_eq_mul]

/-- A continuous `2π`-periodic profile composed with a nonzero integer angular phase has torus
mean equal to its normalized integral over one period, for every phase shift. -/
theorem angularMean_comp_angularPhase {f : ℝ → ℝ} (hf : Continuous f)
    (hperiod : Function.Periodic f (2 * Real.pi)) {m : ℤ × ℤ} (hm : m ≠ 0) (φ : ℝ) :
    angularMean (fun θ => f (angularPhase m φ θ)) =
      (∫ x in (0 : ℝ)..(2 * Real.pi), f x) / (2 * Real.pi) := by
  have hT : 2 * Real.pi ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  suffices h : (∫ x in (0 : ℝ)..(2 * Real.pi),
      ∫ y in (0 : ℝ)..(2 * Real.pi), f (angularPhase m φ (x, y))) =
      (2 * Real.pi) * ∫ x in (0 : ℝ)..(2 * Real.pi), f x by
    rw [angularMean, h, pow_two, mul_div_mul_left _ _ hT]
  by_cases hm₂ : m.2 = 0
  · have hm₁ : m.1 ≠ 0 := fun h₁ => hm (Prod.ext h₁ hm₂)
    simp only [angularPhase, hm₂, Int.cast_zero, zero_mul, add_zero,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul, intervalIntegral.integral_const_mul,
      intervalIntegral_periodic_comp_int_mul_add hf hperiod hm₁ φ]
  · have hinner (x : ℝ) : (∫ y in (0 : ℝ)..(2 * Real.pi), f (angularPhase m φ (x, y))) =
        ∫ y in (0 : ℝ)..(2 * Real.pi), f y := by
      have hphase (y : ℝ) : angularPhase m φ (x, y) =
          (m.2 : ℝ) * y + ((m.1 : ℝ) * x + φ) := by
        unfold angularPhase
        rw [add_comm ((m.1 : ℝ) * x), add_assoc]
      simpa only [hphase] using
        intervalIntegral_periodic_comp_int_mul_add hf hperiod hm₂ ((m.1 : ℝ) * x + φ)
    simp only [hinner, intervalIntegral.integral_const, sub_zero, smul_eq_mul]

end NLW
