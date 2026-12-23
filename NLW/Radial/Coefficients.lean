module

public import Mathlib.Basic.Real.Basic

import NLW.Radial.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Exact radial coefficients in the scaled coordinate -/

public section

namespace NLW

/-- The coefficient of the radial derivative in the scaled equation. -/
@[expose] noncomputable def radialP (α κ R : ℝ) : ℝ :=
  κ - 1 / R + α * κ * ((3 - 2 * (α * κ * R)) / (2 - α * κ * R))

/-- The term independent of the radial derivative in the scaled equation. -/
@[expose] noncomputable def radialC (α L κ R : ℝ) : ℝ :=
  2 * L * (1 - α * κ * R) / (1 - α * L * κ) +
    α * R * ((3 - 2 * (α * κ * R)) / (2 - α * κ * R))

/-- The scaled radial coefficient is `κ` times the original coefficient at slope `v`. -/
theorem radialP_eq_mul_coefficient {α κ R v : ℝ}
    (hα : 0 < α) (hκ : 0 < κ) (hR : 0 < R) (hscale : α * κ * R < 1)
    (hv : v = 1 - α * κ * R) :
    radialP α κ R = κ * ((1 - (1 + 2 * α) * v ^ 2) / (1 - v ^ 2)) := by
  have hden : 1 - (1 - α * κ * R) ^ 2 = (α * κ * R) * (2 - α * κ * R) := by ring
  rw [radialP, hv, hden]
  generalize htwo : 2 - α * κ * R = q
  have hq : 0 < q := by rw [← htwo]; linarith only [hscale]
  field_simp
  rw [← htwo]
  ring

/-- The scaled radial coefficient is positive for slopes below `1 - α`. -/
theorem radialP_pos {α κ R v : ℝ}
    (hα : 0 < α) (hκ : 0 < κ) (hR : 0 < R) (hscale : α * κ * R < 1)
    (hv : v = 1 - α * κ * R) (hvb : v < 1 - α) :
    0 < radialP α κ R := by
  have hv₀ : 0 < v := hv.symm ▸ sub_pos.mpr hscale
  have hα₁ : α < 1 := by linarith only [hv₀, hvb]
  rw [radialP_eq_mul_coefficient hα hκ hR hscale hv]
  exact mul_pos hκ (radial_coefficient_bounds hα hα₁ hv₀.le hvb.le).1

/-- The original radial equation with slope derivative `d` yields the exact scaled balance. -/
theorem radialP_mul_scaled_derivative_eq {α L κ R v d : ℝ}
    (hα : 0 < α) (hκ : 0 < κ) (hR : 0 < R) (hscale : α * κ * R < 1)
    (hLscale : α * L * κ < 1) (hv : v = 1 - α * κ * R)
    (heq : ((1 - (1 + 2 * α) * v ^ 2) / (1 - v ^ 2)) * d =
      2 * (1 - α) - 2 * v * ((1 + α * L * κ) / (1 - α * L * κ))) :
    radialP α κ R * (2 * R - d / (α * κ)) = 2 * κ * radialC α L κ R := by
  have hcancel : radialP α κ R * (d / (α * κ)) =
      ((1 - (1 + 2 * α) * v ^ 2) / (1 - v ^ 2)) * d / α := by
    rw [radialP_eq_mul_coefficient hα hκ hR hscale hv]
    generalize (1 - (1 + 2 * α) * v ^ 2) / (1 - v ^ 2) = A
    field_simp
  rw [mul_sub, hcancel, heq, hv, radialP, radialC]
  generalize htwo : 2 - α * κ * R = q
  generalize hone : 1 - α * L * κ = t
  have hq : 0 < q := by rw [← htwo]; linarith only [hscale]
  have ht : 0 < t := hone ▸ sub_pos.mpr hLscale
  field_simp
  rw [← htwo, ← hone]
  ring

end NLW
