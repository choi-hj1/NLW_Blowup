module

public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Scalar bounds for the radial equation

These are the coefficient bounds and exact derivative identity in the proof of Lemma 3.3, with `b =
1 - α`, `k = 1 + 2 * α` (`ℓ` in the paper), and `c` a real parameter.
-/

public section

namespace NLW

/-- The numerator of the radial coefficient at the endpoint `v = 1 - α`. -/
theorem radial_coefficient_numerator_endpoint (α : ℝ) :
    1 - (1 + 2 * α) * (1 - α) ^ 2 = α ^ 2 * (3 - 2 * α) := by
  ring

/-- On the radial slope interval, the numerator is bounded below by its positive endpoint value. -/
theorem radial_coefficient_numerator_bounds {α v : ℝ}
    (hα : 0 < α) (hα₁ : α < 1) (hv : 0 ≤ v) (hvb : v ≤ 1 - α) :
    0 < α ^ 2 * (3 - 2 * α) ∧
      α ^ 2 * (3 - 2 * α) ≤ 1 - (1 + 2 * α) * v ^ 2 := by
  refine ⟨mul_pos (pow_pos hα 2) (by linarith only [hα₁]), ?_⟩
  rw [← radial_coefficient_numerator_endpoint α]
  exact sub_le_sub_left
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv hvb 2) (by linarith only [hα])) 1

private theorem radial_coefficient_denominator_pos {α v : ℝ}
    (hα : 0 < α) (hv : 0 ≤ v) (hvb : v ≤ 1 - α) : 0 < 1 - v ^ 2 := by
  have hv₁ : v < 1 := by linarith only [hα, hvb]
  rw [show 1 - v ^ 2 = (1 - v) * (1 + v) by ring]
  exact mul_pos (sub_pos.mpr hv₁) (by linarith only [hv])

/-- The radial coefficient is positive and at most one on the whole slope interval. -/
theorem radial_coefficient_bounds {α v : ℝ}
    (hα : 0 < α) (hα₁ : α < 1) (hv : 0 ≤ v) (hvb : v ≤ 1 - α) :
    0 < (1 - (1 + 2 * α) * v ^ 2) / (1 - v ^ 2) ∧
      (1 - (1 + 2 * α) * v ^ 2) / (1 - v ^ 2) ≤ 1 := by
  obtain ⟨hpos, hbound⟩ := radial_coefficient_numerator_bounds hα hα₁ hv hvb
  have hden := radial_coefficient_denominator_pos hα hv hvb
  refine ⟨div_pos (hpos.trans_le hbound) hden, (div_le_one hden).2 ?_⟩
  have hcorr := mul_nonneg hα.le (sq_nonneg v)
  linarith only [hcorr]

/-- The exact derivative identity obtained from the radial equation by clearing denominators. -/
theorem radial_derivative_eq {α v c d : ℝ}
    (hα : 0 < α) (hα₁ : α < 1) (hv : 0 ≤ v) (hvb : v ≤ 1 - α)
    (heq : ((1 - (1 + 2 * α) * v ^ 2) / (1 - v ^ 2)) * d =
      2 * (1 - α) - 2 * v * c) :
    d = 2 * (1 - v * c) - 2 * α / (1 - (1 + 2 * α) * v ^ 2) *
      ((1 - v) ^ 2 * (1 + 2 * v) + 2 * v ^ 3 * (c - 1)) := by
  obtain ⟨hpos, hbound⟩ := radial_coefficient_numerator_bounds hα hα₁ hv hvb
  have hnum := hpos.trans_le hbound
  have hden := radial_coefficient_denominator_pos hα hv hvb
  rw [div_mul_eq_mul_div, div_eq_iff hden.ne'] at heq
  calc
    d = (2 * (1 - α) - 2 * v * c) * (1 - v ^ 2) / (1 - (1 + 2 * α) * v ^ 2) :=
      (eq_div_iff hnum.ne').2 ((mul_comm _ _).trans heq)
    _ = _ := by
      rw [div_mul_eq_mul_div, eq_sub_iff_add_eq, ← add_div, div_eq_iff hnum.ne']
      ring

/-- The radial equation bounds the corrected derivative between `2b` and `2`,
and bounds the derivative by `2 * (1 - v)`. -/
theorem radial_derivative_bounds {α v c d : ℝ}
    (hα : 0 < α) (hα₁ : α < 1) (hv : 0 ≤ v) (hvb : v ≤ 1 - α)
    (hc : 1 ≤ c) (hd : 0 ≤ d)
    (heq : ((1 - (1 + 2 * α) * v ^ 2) / (1 - v ^ 2)) * d =
      2 * (1 - α) - 2 * v * c) :
    2 * (1 - α) ≤ d + 2 * v * c ∧ d + 2 * v * c ≤ 2 ∧ d ≤ 2 * (1 - v) := by
  have hcoeff := (radial_coefficient_bounds hα hα₁ hv hvb).2
  have hlower := mul_le_mul_of_nonneg_right hcoeff hd
  rw [heq, one_mul] at hlower
  obtain ⟨hpos, hbound⟩ := radial_coefficient_numerator_bounds hα hα₁ hv hvb
  have hnum := hpos.trans_le hbound
  have hbracket : 0 ≤ (1 - v) ^ 2 * (1 + 2 * v) + 2 * v ^ 3 * (c - 1) :=
    add_nonneg (mul_nonneg (sq_nonneg _) (by linarith only [hv]))
      (mul_nonneg (mul_nonneg (by linarith only) (pow_nonneg hv 3)) (sub_nonneg.mpr hc))
  have hα₂ : 0 ≤ 2 * α := by linarith only [hα]
  have hcorrection := mul_nonneg (div_nonneg hα₂ hnum.le) hbracket
  have hupper : d ≤ 2 * (1 - v * c) := by
    rw [radial_derivative_eq hα hα₁ hv hvb heq]
    exact sub_le_self _ hcorrection
  have hvc : v ≤ v * c := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hc hv
  exact ⟨by linarith only [hlower], by linarith only [hupper],
    by linarith only [hupper, hvc]⟩

end NLW
