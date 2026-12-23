module

public import NLW.Angular.BurgersWave
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import NLW.Angular.ForcedMean
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Tactic.Ring

/-! # The full-period square integral of a damped Burgers wave -/

public section

open scoped Interval

namespace NLW

private theorem integral_cos_sq_mul_burgJacobian (b n a₀ κ : ℝ) :
    (∫ θ in (0 : ℝ)..2 * Real.pi, Real.cos θ ^ 2 * burgJacobian b n a₀ θ κ) =
      Real.pi := by
  let c := n * a₀ * burgIntegral b κ
  have hcos : Continuous (fun θ => Real.cos θ ^ 2) := Real.continuous_cos.pow 2
  have hcorrection : Continuous (fun θ => c * (Real.cos θ ^ 2 * Real.sin θ)) :=
    continuous_const.mul (hcos.mul Real.continuous_sin)
  have hprimitive (θ : ℝ) : HasDerivAt (fun z => -(c / 3) * Real.cos z ^ 3)
      (c * (Real.cos θ ^ 2 * Real.sin θ)) θ := by
    refine (((Real.hasDerivAt_cos θ).fun_pow 3).const_mul (-(c / 3))).congr_deriv ?_
    ring
  have hzero : (∫ θ in (0 : ℝ)..2 * Real.pi, c * (Real.cos θ ^ 2 * Real.sin θ)) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hprimitive θ)
      (hcorrection.intervalIntegrable _ _)]
    rw [Real.cos_two_pi, Real.cos_zero, sub_self]
  calc
    _ = ∫ θ in (0 : ℝ)..2 * Real.pi, Real.cos θ ^ 2 - c * (Real.cos θ ^ 2 * Real.sin θ) := by
      apply intervalIntegral.integral_congr
      intro θ _
      change Real.cos θ ^ 2 * (1 - c * Real.sin θ) = _
      ring
    _ = Real.pi := by
      rw [intervalIntegral.integral_sub (hcos.intervalIntegrable _ _)
        (hcorrection.intervalIntegrable _ _), hzero, sub_zero, integral_cos_sq]
      simp only [Real.sin_two_pi, Real.sin_zero, mul_zero, sub_zero, zero_add]
      ring

/-- Before angular crossing, the square integral over one period is `π` times
the square of the damped initial amplitude at the spatial footpoint. -/
theorem integral_burgWave_sq {b n κ : ℝ} {v y : ℝ × ℝ} {a : ℝ × ℝ → ℝ}
    (hnc : |n * a (y - (κ - 1) • v) * burgIntegral b κ| < 1) :
    (∫ θ in (0 : ℝ)..2 * Real.pi, burgWave b n v a (κ, y, θ) ^ 2) =
      Real.pi * (a (y - (κ - 1) • v) * Real.exp (-b * (κ - 1))) ^ 2 := by
  let y₀ := y - (κ - 1) • v
  let c := n * a y₀ * burgIntegral b κ
  let A := a y₀ * Real.exp (-b * (κ - 1))
  let g (θ : ℝ) := burgWave b n v a (κ, y, θ) ^ 2
  have hinv : Continuous (fun θ : ℝ => burgInverse (c, θ)) := by
    refine continuous_iff_continuousAt.mpr fun θ => ?_
    exact (has_fderiv_at_burg_inverse (p := (c, θ)) hnc).continuousAt.comp
      (continuous_const.prodMk continuous_id).continuousAt
  have hg : Continuous g := by
    change Continuous (fun θ => (a y₀ * Real.cos (burgInverse (c, θ)) *
      Real.exp (-b * (κ - 1))) ^ 2)
    exact ((continuous_const.mul (Real.continuous_cos.comp hinv)).mul continuous_const).pow 2
  have hperiod : Function.Periodic g (2 * Real.pi) := by
    intro θ
    exact congrArg (fun x : ℝ => x ^ 2) (periodic_burgWave hnc θ)
  have hpull := integral_burgCharacteristic_angle_mul_jacobian
    (b := b) (n := n) (a₀ := a y₀) (s := κ) (v := v) (y₀ := y₀) (m := 1) hg
    (by simpa only [Nat.cast_one, mul_one] using hperiod)
  have hy : y₀ + (κ - 1) • v = y := sub_add_cancel _ _
  change (∫ θ in (0 : ℝ)..2 * Real.pi, g θ) = Real.pi * A ^ 2
  calc
    _ = ∫ θ in (0 : ℝ)..2 * Real.pi,
        g (burgCharacteristic b n (a y₀) v y₀ θ κ).2.2 * burgJacobian b n (a y₀) θ κ := by
      simpa only [Nat.cast_one, mul_one] using hpull.symm
    _ = ∫ θ in (0 : ℝ)..2 * Real.pi,
        A ^ 2 * (Real.cos θ ^ 2 * burgJacobian b n (a y₀) θ κ) := by
      apply intervalIntegral.integral_congr
      intro θ _
      have hpath : burgCharacteristic b n (a y₀) v y₀ θ κ = (κ, y, θ + c * Real.cos θ) := by
        change (κ, y₀ + (κ - 1) • v, θ + c * Real.cos θ) = _
        rw [hy]
      have heval := burgWave_burgCharacteristic (v := v) (y₀ := y₀) hnc θ
      rw [hpath] at heval
      change burgWave b n v a (κ, y, θ + c * Real.cos θ) ^ 2 *
        burgJacobian b n (a y₀) θ κ = _
      rw [heval]
      unfold A
      ring
    _ = Real.pi * A ^ 2 := by
      rw [intervalIntegral.integral_const_mul, integral_cos_sq_mul_burgJacobian, mul_comm]

/-- The square integral of a Burgers wave over one period is invariant under
an arbitrary constant translation of the angle. -/
theorem integral_burgWave_sq_angle_add {b n κ : ℝ} {v y : ℝ × ℝ} {a : ℝ × ℝ → ℝ}
    (hnc : |n * a (y - (κ - 1) • v) * burgIntegral b κ| < 1) (δ : ℝ) :
    (∫ θ in (0 : ℝ)..2 * Real.pi, burgWave b n v a (κ, y, θ + δ) ^ 2) =
      Real.pi * (a (y - (κ - 1) • v) * Real.exp (-b * (κ - 1))) ^ 2 := by
  have hperiod : Function.Periodic (fun θ => burgWave b n v a (κ, y, θ) ^ 2)
      (2 * Real.pi) := by
    intro θ
    exact congrArg (fun x : ℝ => x ^ 2) (periodic_burgWave hnc θ)
  rw [intervalIntegral.integral_comp_add_right (fun θ => burgWave b n v a (κ, y, θ) ^ 2),
    zero_add, add_comm (2 * Real.pi) δ]
  simpa only [zero_add, integral_burgWave_sq hnc] using hperiod.intervalIntegral_add_eq δ 0

end NLW
