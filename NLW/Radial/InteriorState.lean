module

public import NLW.Radial.Reference

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Bounds on the normalized radial interior state -/

public section

namespace NLW

/-- The radial coefficient at slope `v` and parameter `α`. -/
@[expose] noncomputable def radialA (α v : ℝ) : ℝ :=
  (1 - (1 + 2 * α) * v ^ 2) / (1 - v ^ 2)

/-- The radial slope, the two ratios normalized by its deficit, the ratio
`t / radialA α (v s)`, and the scale `t` at radius `s`. -/
@[expose] noncomputable def interiorState (α t : ℝ) (v : ℝ → ℝ) (s : ℝ) :
    ℝ × ℝ × ℝ × ℝ × ℝ :=
  (v s, α / (1 - v s), (Real.cosh s / Real.sinh s - 1) / (1 - v s),
    t / radialA α (v s), t)

/-- At radii at least one, the excess of the hyperbolic cotangent over one
is at most four times `Real.exp (-2 * s)`. -/
theorem cosh_div_sinh_sub_one_le_four_mul_exp {s : ℝ} (hs : 1 ≤ s) :
    Real.cosh s / Real.sinh s - 1 ≤ 4 * Real.exp (-2 * s) := by
  have hsinh := Real.sinh_pos_iff.mpr (zero_lt_one.trans_le hs)
  have hexp_half : Real.exp (-2 * s) ≤ 1 / 2 := by
    rw [show -2 * s = -(2 * s) by ring, Real.exp_neg, inv_eq_one_div,
      div_le_div_iff₀ (Real.exp_pos _) (by norm_num : (0 : ℝ) < 2)]
    linarith only [hs, Real.add_one_le_exp (2 * s)]
  have hprod : Real.sinh s * Real.exp (-s) = (1 - Real.exp (-2 * s)) / 2 := by
    have hunit : Real.exp s * Real.exp (-s) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hsq : Real.exp (-s) * Real.exp (-s) = Real.exp (-2 * s) := by
      rw [← Real.exp_add, show -s + -s = -2 * s by ring]
    calc
      Real.sinh s * Real.exp (-s) =
          (Real.exp s * Real.exp (-s) - Real.exp (-s) * Real.exp (-s)) / 2 := by
        rw [Real.sinh_eq]
        ring
      _ = _ := by rw [hunit, hsq]
  have hden : 0 < (1 - Real.exp (-2 * s)) / 2 := by linarith only [hexp_half]
  rw [div_sub_one hsinh.ne', Real.cosh_sub_sinh,
    ← mul_div_mul_right _ _ (Real.exp_ne_zero (-s)), hprod,
    ← Real.exp_add, show -s + -s = -2 * s by ring]
  apply (div_le_iff₀ hden).2
  calc
    Real.exp (-2 * s) = Real.exp (-2 * s) * 1 := (mul_one _).symm
    _ ≤ Real.exp (-2 * s) * (4 * ((1 - Real.exp (-2 * s)) / 2)) :=
      mul_le_mul_of_nonneg_left (by linarith only [hexp_half]) (Real.exp_nonneg _)
    _ = _ := by ring

/-- The interior state lies in the coordinatewise box with upper corner
`(1, 1, 8, 1, 1)` under the radial comparison and scale bounds. -/
theorem interiorState_mem_Icc {α t s : ℝ} {v : ℝ → ℝ}
    (hα : 0 < α) (hs : 1 ≤ s) (hv_pos : 0 < v s) (hv_lt : v s < 1 - α)
    (hv_ref : v s ≤ radialReference s) (ht_pos : 0 < t) (ht_le : t ≤ 1)
    (ht_A : t ≤ radialA α (v s)) :
    interiorState α t v s ∈ Set.Icc (0, 0, 0, 0, 0) (1, 1, 8, 1, 1) := by
  have hs_pos : 0 < s := zero_lt_one.trans_le hs
  have hv_one : v s < 1 := lt_trans hv_lt (sub_lt_self _ hα)
  have hdeficit : 0 < 1 - v s := sub_pos.mpr hv_one
  have hA : 0 < radialA α (v s) := ht_pos.trans_le ht_A
  have hsinh := Real.sinh_pos_iff.mpr hs_pos
  have hcoth : 0 ≤ Real.cosh s / Real.sinh s - 1 := by
    rw [div_sub_one hsinh.ne', Real.cosh_sub_sinh]
    exact div_nonneg (Real.exp_nonneg _) hsinh.le
  have hdecay : Real.exp (-2 * s) ≤ 1 - v s := by
    calc
      Real.exp (-2 * s) ≤ (1 / 2) * (1 + s) * Real.exp (-2 * s) :=
        le_mul_of_one_le_left (Real.exp_nonneg _) (by linarith only [hs])
      _ ≤ 1 - radialReference s := (one_sub_radialReference_bounds hs_pos.le).1
      _ ≤ 1 - v s := sub_le_sub_left hv_ref 1
  have hcoth_le : (Real.cosh s / Real.sinh s - 1) / (1 - v s) ≤ 8 := by
    apply (div_le_iff₀ hdeficit).2
    calc
      Real.cosh s / Real.sinh s - 1 ≤ 4 * Real.exp (-2 * s) :=
        cosh_div_sinh_sub_one_le_four_mul_exp hs
      _ ≤ 8 * Real.exp (-2 * s) :=
        mul_le_mul_of_nonneg_right (by norm_num) (Real.exp_nonneg _)
      _ ≤ 8 * (1 - v s) := mul_le_mul_of_nonneg_left hdecay (by norm_num)
  refine Set.mem_Icc.mpr ⟨⟨hv_pos.le, div_nonneg hα.le hdeficit.le,
    div_nonneg hcoth hdeficit.le, div_nonneg ht_pos.le hA.le, ht_pos.le⟩,
    ⟨hv_one.le, ?_, hcoth_le, (div_le_one hA).mpr ht_A, ht_le⟩⟩
  exact (div_le_one hdeficit).mpr (by linarith only [hv_lt])

end NLW
