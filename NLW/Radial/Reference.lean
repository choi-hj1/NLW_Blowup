module

public import NLW.Radial.Comparison
public import NLW.Radial.Decay
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Uniform deficit bounds for the radial reference profile -/

public section

open Set

namespace NLW

/-- The reference profile takes value zero at the origin. -/
@[simp] theorem radialReference_zero : radialReference 0 = 0 := by
  simp only [radialReference, Real.sinh_zero, div_zero, zero_div, sub_zero]

private theorem one_sub_exp_neg_sq_le {u : ℝ} (hu : 0 ≤ u) :
    (1 - Real.exp (-u)) ^ 2 ≤ 2 * (u - 1 + Real.exp (-u)) := by
  let f := fun t : ℝ => 2 * (t - 1 + Real.exp (-t)) - (1 - Real.exp (-t)) ^ 2
  have hf (t : ℝ) : HasDerivAt f (2 * (1 - Real.exp (-t)) ^ 2) t := by
    have hE : HasDerivAt (fun t : ℝ => Real.exp (-t)) (-Real.exp (-t)) t := by
      simpa only [mul_neg, mul_one] using (hasDerivAt_neg t).exp
    convert ((((hasDerivAt_id' t).sub_const 1).fun_add hE).const_mul (2 : ℝ)).fun_sub
      ((hE.const_sub 1).fun_pow 2) using 1
    norm_num
    ring
  have hm := monotone_of_deriv_nonneg
    (f := f) (fun t => (hf t).differentiableAt) fun t => by
      rw [(hf t).deriv]
      exact mul_nonneg zero_le_two (sq_nonneg _)
  have h₀ : f 0 = 0 := by
    simp only [f, neg_zero, Real.exp_zero]
    norm_num
  have h := hm hu
  rw [h₀] at h
  exact sub_nonneg.mp h

private theorem exp_neg_two_mul_le_deficit {x : ℝ} (hx : 0 < x) :
    Real.exp (-2 * x) ≤ 1 - radialReference x := by
  let q := Real.exp (-2 * x)
  have hq : q < 1 := Real.exp_lt_one_iff.mpr (by linarith only [hx])
  have hden : 0 < (1 - q) ^ 2 := pow_pos (sub_pos.mpr hq) 2
  have hnum : (1 - q) ^ 2 ≤ 4 * x - 2 + 2 * q := by
    have h := one_sub_exp_neg_sq_le (show 0 ≤ 2 * x by positivity)
    rw [show -(2 * x) = -2 * x by ring] at h
    linarith only [h]
  rw [radialReference, one_sub_radial_reference_eq hx, mul_div_assoc]
  have hratio : 1 ≤ (4 * x - 2 + 2 * q) / (1 - q) ^ 2 :=
    (le_div_iff₀ hden).mpr ((one_mul _).trans_le hnum)
  exact (mul_one q).symm.trans_le (mul_le_mul_of_nonneg_left hratio (Real.exp_nonneg _))

/-- On the entire nonnegative axis, the deficit of the radial reference is between
one half and sixteen times `(1 + x) * Real.exp (-2 * x)`. -/
theorem one_sub_radialReference_bounds {x : ℝ} (hx : 0 ≤ x) :
    (1 / 2) * (1 + x) * Real.exp (-2 * x) ≤ 1 - radialReference x ∧
      1 - radialReference x ≤ 16 * (1 + x) * Real.exp (-2 * x) := by
  rcases hx.eq_or_lt with rfl | hx_pos
  · simp only [radialReference_zero, mul_zero, Real.exp_zero, add_zero, sub_zero, mul_one]
    norm_num
  by_cases hlarge : 1 ≤ x
  · have h := one_sub_radial_reference_bounds hlarge
    change (1 + x) * Real.exp (-2 * x) ≤ 1 - radialReference x ∧
      1 - radialReference x ≤ 16 * (1 + x) * Real.exp (-2 * x) at h
    refine ⟨?_, h.2⟩
    rw [mul_assoc]
    exact (mul_le_of_le_one_left
      (mul_nonneg (by linarith only [hx]) (Real.exp_nonneg _)) (by norm_num)).trans h.1
  · have hxle : x ≤ 1 := le_of_not_ge hlarge
    have hhalf : (1 / 2 : ℝ) * (1 + x) ≤ 1 := by linarith only [hxle]
    refine ⟨(mul_le_of_le_one_left (Real.exp_nonneg _) hhalf).trans
      (exp_neg_two_mul_le_deficit hx_pos), ?_⟩
    have hexp₁ : Real.exp 1 ≤ 3 := by
      have h := Real.exp_le_two_add_div_two_sub (x := 1) zero_le_one (by norm_num)
      norm_num at h ⊢
      exact h
    have hexp₂ : Real.exp 2 ≤ 16 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add, ← pow_two]
      exact (pow_le_pow_left₀ (Real.exp_nonneg _) hexp₁ 2).trans (by norm_num)
    have hweight : 1 ≤ 16 * Real.exp (-2 * x) := by
      calc
        1 = Real.exp 2 * Real.exp (-2 : ℝ) := by
          rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
        _ ≤ 16 * Real.exp (-2 : ℝ) :=
          mul_le_mul_of_nonneg_right hexp₂ (Real.exp_nonneg _)
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (by linarith only [hxle])) (by norm_num)
    calc
      1 - radialReference x ≤ 1 := sub_le_self _ (radialReference_pos hx_pos).le
      _ ≤ 16 * Real.exp (-2 * x) := hweight
      _ ≤ _ := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (le_mul_of_one_le_left (Real.exp_nonneg _) (le_add_of_nonneg_right hx)) (by norm_num)

end NLW
