module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Decay of the radial reference profile

The exponential formula for the deficit of the reference profile in Section 3.2 gives explicit
two-sided bounds for radii at least one.
-/

public section

namespace NLW

/-- The deficit of the radial reference profile at a positive radius has an exact
expression in terms of `Real.exp (-2 * x)`. -/
theorem one_sub_radial_reference_eq {x : ℝ} (hx : 0 < x) :
    1 - (Real.cosh x / Real.sinh x - x / (Real.sinh x) ^ 2) =
      Real.exp (-2 * x) * (4 * x - 2 + 2 * Real.exp (-2 * x)) /
        (1 - Real.exp (-2 * x)) ^ 2 := by
  have hsq : Real.exp (-2 * x) = Real.exp (-x) ^ 2 := by
    rw [show -2 * x = -x + -x by ring, Real.exp_add, pow_two]
  have hprod : Real.exp (-x) * Real.exp x = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have he : Real.exp (-x) ≠ 0 := Real.exp_ne_zero _
  have hs : Real.sinh x = (1 - Real.exp (-x) ^ 2) / (2 * Real.exp (-x)) := by
    apply (eq_div_iff (mul_ne_zero (by norm_num) he)).2
    calc
      Real.sinh x * (2 * Real.exp (-x)) = Real.exp (-x) * Real.exp x - Real.exp (-x) ^ 2 := by
        rw [Real.sinh_eq]
        ring
      _ = 1 - Real.exp (-x) ^ 2 := by rw [hprod]
  have hden : 1 - Real.exp (-x) ^ 2 ≠ 0 := by
    rw [← hsq]
    exact (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith only [hx]))).ne'
  calc
    1 - (Real.cosh x / Real.sinh x - x / (Real.sinh x) ^ 2) =
        (x - (Real.cosh x - Real.sinh x) * Real.sinh x) / (Real.sinh x) ^ 2 := by
      field_simp [Real.sinh_ne_zero.mpr hx.ne']
      ring
    _ = _ := by
      rw [Real.cosh_sub_sinh, hs, hsq]
      field_simp [he, hden]
      ring

/-- At radii at least one, the deficit of the radial reference profile lies between
one and sixteen times `(1 + x) * Real.exp (-2 * x)`. -/
theorem one_sub_radial_reference_bounds {x : ℝ} (hx : 1 ≤ x) :
    (1 + x) * Real.exp (-2 * x) ≤
        1 - (Real.cosh x / Real.sinh x - x / (Real.sinh x) ^ 2) ∧
      1 - (Real.cosh x / Real.sinh x - x / (Real.sinh x) ^ 2) ≤
        16 * (1 + x) * Real.exp (-2 * x) := by
  rw [one_sub_radial_reference_eq (by linarith only [hx]), mul_div_assoc]
  let q := Real.exp (-2 * x)
  have hq : 0 ≤ q := (Real.exp_pos _).le
  have hq_half : q ≤ 1 / 2 := by
    change Real.exp (-2 * x) ≤ 1 / 2
    rw [show -2 * x = -(2 * x) by ring, Real.exp_neg, inv_eq_one_div,
      div_le_div_iff₀ (Real.exp_pos _) (by norm_num : (0 : ℝ) < 2)]
    linarith only [hx, Real.add_one_le_exp (2 * x)]
  have hden_pos : 0 < (1 - q) ^ 2 := pow_pos (by linarith only [hq_half]) 2
  have hden_le : (1 - q) ^ 2 ≤ 1 := by
    calc
      (1 - q) ^ 2 ≤ (1 : ℝ) ^ 2 :=
        pow_le_pow_left₀ (by linarith only [hq_half]) (by linarith only [hq]) _
      _ = 1 := one_pow _
  have hden_ge : 1 / 4 ≤ (1 - q) ^ 2 := by
    calc
      (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 := by norm_num
      _ ≤ (1 - q) ^ 2 :=
        pow_le_pow_left₀ (by norm_num) (by linarith only [hq_half]) _
  have hl : 1 + x ≤ (4 * x - 2 + 2 * q) / (1 - q) ^ 2 := by
    apply (le_div_iff₀ hden_pos).2
    calc
      (1 + x) * (1 - q) ^ 2 ≤ 1 + x :=
        mul_le_of_le_one_right (by linarith only [hx]) hden_le
      _ ≤ 4 * x - 2 + 2 * q := by linarith only [hx, hq]
  have hu : (4 * x - 2 + 2 * q) / (1 - q) ^ 2 ≤ 16 * (1 + x) := by
    apply (div_le_iff₀ hden_pos).2
    calc
      4 * x - 2 + 2 * q ≤ 4 * (1 + x) := by linarith only [hq_half]
      _ = 16 * (1 + x) * (1 / 4) := by ring
      _ ≤ 16 * (1 + x) * (1 - q) ^ 2 :=
        mul_le_mul_of_nonneg_left hden_ge (by linarith only [hx])
  rw [mul_comm (1 + x) q, mul_comm (16 * (1 + x)) q]
  exact ⟨mul_le_mul_of_nonneg_left hl hq, mul_le_mul_of_nonneg_left hu hq⟩

end NLW
