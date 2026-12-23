module

public import NLW.Radial.Coordinates
public import NLW.Radial.Coefficients
import NLW.Radial.Bounds
import Mathlib.Tactic.Linarith

/-! # The exact radial transport equation in the logarithmic radius -/

public section

namespace NLW

/-- The original radial equation makes the scaled slope ratio an increasing
clock. The exact coefficient of its derivative is positive and at most kappa. -/
theorem radial_scaled_clock {α L ξ : ℝ} {v : ℝ → ℝ}
    (hα : 0 < α) (hL : 0 < L) (hξ : 0 < ξ) (hv : DifferentiableAt ℝ v ξ)
    (hv₀ : 0 < v ξ) (hv₁ : v ξ < 1 - α)
    (heq : ((1 - (1 + 2 * α) * (v ξ) ^ 2) / (1 - (v ξ) ^ 2)) * deriv v ξ =
      2 * (1 - α) - 2 * v ξ * (Real.cosh ξ / Real.sinh ξ)) :
    let κ := radialKappa α L ξ
    let R := radialRatio α L v ξ
    let P := radialP α κ R
    let C := radialC α L κ R
    0 < R ∧ DifferentiableAt ℝ (radialRatio α L v) ξ ∧
      0 < P ∧ P ≤ κ ∧ 0 < C ∧
      P * deriv (radialRatio α L v) ξ = 2 * κ * C ∧
      0 < deriv (radialRatio α L v) ξ ∧ 1 < κ * R := by
  intro κ R P C
  have hκ : 0 < κ := radial_kappa_pos hα hL
  have hvlt : v ξ < 1 := hv₁.trans (sub_lt_self 1 hα)
  have hR : 0 < R := radial_ratio_pos hα hL hvlt
  have hscaleEq : α * κ * R = 1 - v ξ := by
    change (α * κ) * ((1 - v ξ) / (α * κ)) = 1 - v ξ
    exact mul_div_cancel₀ _ (mul_pos hα hκ).ne'
  have hscale : α * κ * R < 1 := by
    rw [hscaleEq]
    exact sub_lt_self 1 hv₀
  have hvEq : v ξ = 1 - α * κ * R := by
    rw [hscaleEq, sub_sub_cancel]
  have hLscale : α * L * κ < 1 := mul_radial_kappa_lt_one hα hL hξ
  have hP : 0 < P := radialP_pos hα hκ hR hscale hvEq hv₁
  have hPκ : P ≤ κ := by
    have hα₁ : α < 1 := by linarith only [hv₀, hv₁]
    change radialP α κ R ≤ κ
    rw [radialP_eq_mul_coefficient hα hκ hR hscale hvEq]
    exact mul_le_of_le_one_right hκ.le (radial_coefficient_bounds hα hα₁ hv₀.le hv₁.le).2
  have hC : 0 < C := by
    change 0 < radialC α L κ R
    rw [radialC]
    exact add_pos
      (div_pos (mul_pos (mul_pos zero_lt_two hL) (sub_pos.mpr hscale)) (sub_pos.mpr hLscale))
      (mul_pos (mul_pos hα hR)
        (div_pos (by linarith only [hscale]) (by linarith only [hscale])))
  have hd := hasDerivAt_radial_ratio hα hL hv.hasDerivAt
  have hbalance : P * deriv (radialRatio α L v) ξ = 2 * κ * C := by
    rw [hd.deriv]
    rw [cosh_div_sinh_eq_radial_kappa hα hL hξ] at heq
    exact radialP_mul_scaled_derivative_eq hα hκ hR hscale hLscale hvEq heq
  have hderiv_pos : 0 < deriv (radialRatio α L v) ξ := by
    apply (mul_pos_iff_of_pos_left hP).mp
    rw [hbalance]
    exact mul_pos (mul_pos zero_lt_two hκ) hC
  have hκR : 1 < κ * R := by
    apply (mul_lt_mul_iff_of_pos_left hα).mp
    rw [mul_one, ← mul_assoc, hscaleEq]
    linarith only [hv₁]
  exact ⟨hR, hd.differentiableAt, hP, hPκ, hC, hbalance, hderiv_pos, hκR⟩

end NLW
