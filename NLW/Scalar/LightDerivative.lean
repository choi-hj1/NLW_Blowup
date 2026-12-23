module

public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The light-ray derivative of the null radial coordinate -/

public section

namespace NLW

/-- The null radial coordinate at time `T` for the radial profile `r`. -/
@[expose] noncomputable def lightCoordinate (α L : ℝ) (r : ℝ → ℝ) (T : ℝ) : ℝ :=
  (T - r T) / (α * L * (T + r T))

/-- Along a light ray, the radial velocity `1 - z` gives the exact derivative of `κ`. -/
theorem hasDerivAt_lightCoordinate {α L T z : ℝ} {r : ℝ → ℝ}
    (hα : 0 < α) (hL : 0 < L) (hq : 0 < T + r T)
    (hr : HasDerivAt r (1 - z) T) :
    HasDerivAt (lightCoordinate α L r)
      ((z - α * L * lightCoordinate α L r T * (2 - z)) / (α * L * (T + r T))) T := by
  have hden : 0 < α * L * (T + r T) := mul_pos (mul_pos hα hL) hq
  have hnum : HasDerivAt (fun t ↦ t - r t) z T := by
    convert (hasDerivAt_id' T).sub hr using 1
    ring
  have hsum : HasDerivAt (fun t ↦ t + r t) (2 - z) T := by
    convert (hasDerivAt_id' T).add hr using 1
    ring
  have hvalue :
      (z * (α * L * (T + r T)) - (T - r T) * (α * L * (2 - z))) /
          (α * L * (T + r T)) ^ 2 =
        (z - α * L * lightCoordinate α L r T * (2 - z)) / (α * L * (T + r T)) := by
    unfold lightCoordinate
    generalize α * L * (T + r T) = d at hden ⊢
    field_simp [hden.ne']
  rw [← hvalue]
  exact hnum.fun_div (hsum.const_mul (α * L)) hden.ne'

/-- The numerator of the light-ray derivative is at least half the angular factor. -/
theorem half_le_lightCoordinate_deriv_num {α L κ z u : ℝ}
    (hα : 0 < α) (hL : 0 < L) (hαmax : α ≤ 1 / 4)
    (hzu : L * u ≤ z) (hκ : |κ| ≤ u) (hz₀ : 0 ≤ z) (hz₂ : z ≤ 2) :
    z / 2 ≤ z - α * L * κ * (2 - z) := by
  have hu : 0 ≤ u := (abs_nonneg κ).trans hκ
  have hκu : κ ≤ u := (le_abs_self κ).trans hκ
  have hκz : κ * (2 - z) ≤ u * 2 :=
    (mul_le_mul_of_nonneg_right hκu (sub_nonneg.mpr hz₂)).trans
      (mul_le_mul_of_nonneg_left (sub_le_self 2 hz₀) hu)
  have hcorrection : α * L * κ * (2 - z) ≤ z / 2 := calc
    α * L * κ * (2 - z) = (α * L) * (κ * (2 - z)) := by ring
    _ ≤ α * L * (u * 2) := mul_le_mul_of_nonneg_left hκz (mul_pos hα hL).le
    _ = (2 * α) * (L * u) := by ring
    _ ≤ (1 / 2) * (L * u) :=
      mul_le_mul_of_nonneg_right (by linarith only [hαmax]) (mul_nonneg hL.le hu)
    _ ≤ z / 2 := by linarith only [hzu]
  linarith only [hcorrection]

/-- The time derivative has the uniform lower bound `u / (2 * α * (T + r T))`. -/
theorem lightCoordinate_deriv_ge {α L T z u : ℝ} {r : ℝ → ℝ}
    (hα : 0 < α) (hL : 0 < L) (hq : 0 < T + r T)
    (hr : HasDerivAt r (1 - z) T) (hαmax : α ≤ 1 / 4)
    (hzu : L * u ≤ z) (hκ : |lightCoordinate α L r T| ≤ u)
    (hz₀ : 0 ≤ z) (hz₂ : z ≤ 2) :
    u / (2 * α * (T + r T)) ≤ deriv (lightCoordinate α L r) T := by
  have hden : 0 < α * L * (T + r T) := mul_pos (mul_pos hα hL) hq
  rw [(hasDerivAt_lightCoordinate hα hL hq hr).deriv]
  calc
    u / (2 * α * (T + r T)) = (L * u / 2) / (α * L * (T + r T)) := by
      field_simp [hα.ne', hL.ne', hq.ne']
    _ ≤ (z / 2) / (α * L * (T + r T)) :=
      div_le_div_of_nonneg_right (by linarith only [hzu]) hden.le
    _ ≤ _ := div_le_div_of_nonneg_right
      (half_le_lightCoordinate_deriv_num hα hL hαmax hzu hκ hz₀ hz₂) hden.le

/-- The light-coordinate derivative is strictly positive when the scale `u` is positive. -/
theorem lightCoordinate_deriv_pos {α L T z u : ℝ} {r : ℝ → ℝ}
    (hα : 0 < α) (hL : 0 < L) (hq : 0 < T + r T)
    (hr : HasDerivAt r (1 - z) T) (hαmax : α ≤ 1 / 4)
    (hzu : L * u ≤ z) (hκ : |lightCoordinate α L r T| ≤ u)
    (hz₀ : 0 ≤ z) (hz₂ : z ≤ 2) (hu : 0 < u) :
    0 < deriv (lightCoordinate α L r) T :=
  (div_pos hu (mul_pos (mul_pos (by norm_num) hα) hq)).trans_le
    (lightCoordinate_deriv_ge hα hL hq hr hαmax hzu hκ hz₀ hz₂)

end NLW
