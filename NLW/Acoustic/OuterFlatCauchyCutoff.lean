module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Algebra.Ring.Periodic

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Smooth modifications of functions of one variable

Lemma B.4(iii), shrinking domains: the time matrix is modified smoothly so that it keeps its
positive lower bound, a factor is modified where it could vanish, and the slow variables are
periodized on a box which is larger than the disk.
-/

public section

namespace NLW

open Set
open scoped Topology ContDiff

/-- A smooth function which equals `v` for `v ≥ 2 c` and is at least `c`. -/
@[expose] noncomputable def flatFloor (c v : ℝ) : ℝ := c + (v - c) * Real.smoothTransition ((v - c) / c)

theorem contDiff_flatFloor (c : ℝ) : ContDiff ℝ ∞ (flatFloor c) :=
  contDiff_const.add ((contDiff_id.sub contDiff_const).mul
    (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const c)))

theorem le_flatFloor {c : ℝ} (hc : 0 < c) (v : ℝ) : c ≤ flatFloor c v := by
  unfold flatFloor
  rcases le_total v c with h | h
  · rw [Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hc.le), mul_zero, add_zero]
  · exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr h) (Real.smoothTransition.nonneg _))

theorem flatFloor_eq {c v : ℝ} (hc : 0 < c) (h : 2 * c ≤ v) : flatFloor c v = v := by
  unfold flatFloor
  rw [Real.smoothTransition.one_of_one_le ((one_le_div hc).mpr (by linarith only [h])), mul_one]
  ring

/-- A smooth function which equals `v` for `|v| ≤ 1 / 2` and is at most `3 / 4`
in absolute value. -/
@[expose] noncomputable def flatCut (v : ℝ) : ℝ :=
  v * Real.smoothTransition ((9 / 16 - v ^ 2) / (5 / 16))

theorem contDiff_flatCut : ContDiff ℝ ∞ flatCut :=
  contDiff_id.mul (Real.smoothTransition.contDiff.comp
    ((contDiff_const.sub (contDiff_id.pow 2)).div_const _))

theorem abs_flatCut_le (v : ℝ) : |flatCut v| ≤ 3 / 4 := by
  unfold flatCut
  rw [abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg _)]
  rcases le_or_gt |v| (3 / 4) with h | h
  · exact (mul_le_of_le_one_right (abs_nonneg v) (Real.smoothTransition.le_one _)).trans h
  · have h₁ : 9 / 16 ≤ v ^ 2 := by
      rw [← sq_abs]
      have := pow_le_pow_left₀ (by norm_num) h.le 2
      linarith only [this]
    rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
      (by linarith only [h₁]) (by norm_num)), mul_zero]
    norm_num

theorem flatCut_eq {v : ℝ} (h : |v| ≤ 1 / 2) : flatCut v = v := by
  have h₁ : v ^ 2 ≤ 1 / 4 := by
    rw [← sq_abs]
    have := pow_le_pow_left₀ (abs_nonneg v) h 2
    linarith only [this]
  unfold flatCut
  rw [Real.smoothTransition.one_of_one_le ((one_le_div (by norm_num)).mpr
    (by linarith only [h₁])), mul_one]

theorem one_add_flatCut_pos (v : ℝ) : 0 < 1 + flatCut v := by
  have := (abs_le.mp (abs_flatCut_le v)).1
  linarith only [this]

/-- A smooth function which equals `v / (1 + v)` for `|v| ≤ 1 / 2`. -/
@[expose] noncomputable def flatQuotient (v : ℝ) : ℝ := flatCut v * (1 + flatCut v)⁻¹

theorem contDiff_flatQuotient : ContDiff ℝ ∞ flatQuotient :=
  contDiff_flatCut.mul ((contDiff_const.add contDiff_flatCut).inv fun v ↦ (one_add_flatCut_pos v).ne')

theorem flatQuotient_eq {v : ℝ} (h : |v| ≤ 1 / 2) : flatQuotient v = v * (1 + v)⁻¹ := by
  rw [flatQuotient, flatCut_eq h]

/-- A periodic function which equals one near `1 / 2` and vanishes near the
integers. -/
@[expose] noncomputable def flatNear (s : ℝ) : ℝ :=
  Real.smoothTransition ((Real.cos (2 * Real.pi * (s - 1 / 2)) - 3 / 4) * 10)

/-- A smooth function of period one which equals `s - 1 / 2` near `1 / 2`. -/
@[expose] noncomputable def flatSaw (s : ℝ) : ℝ :=
  Real.smoothTransition (4 * Real.cos (2 * Real.pi * (s - 1 / 2)) - 1) *
    (Real.arctan (Real.sin (2 * Real.pi * (s - 1 / 2)) /
      flatFloor (1 / 8) (Real.cos (2 * Real.pi * (s - 1 / 2)))) / (2 * Real.pi))

private theorem contDiff_angle : ContDiff ℝ ∞ fun s : ℝ ↦ 2 * Real.pi * (s - 1 / 2) :=
  contDiff_const.mul (contDiff_id.sub contDiff_const)

theorem contDiff_flatNear : ContDiff ℝ ∞ flatNear :=
  Real.smoothTransition.contDiff.comp
    (((Real.contDiff_cos.comp contDiff_angle).sub contDiff_const).mul contDiff_const)

theorem contDiff_flatSaw : ContDiff ℝ ∞ flatSaw := by
  have hc := Real.contDiff_cos.comp contDiff_angle
  have hs := Real.contDiff_sin.comp contDiff_angle
  refine (Real.smoothTransition.contDiff.comp ((contDiff_const.mul hc).sub contDiff_const)).mul
    ((Real.contDiff_arctan.comp (hs.div ((contDiff_flatFloor _).comp hc) fun s ↦ ?_)).div_const _)
  exact ((by norm_num : (0 : ℝ) < 1 / 8).trans_le (le_flatFloor (by norm_num) _)).ne'

private theorem angle_add_one (s : ℝ) :
    2 * Real.pi * (s + 1 - 1 / 2) = 2 * Real.pi * (s - 1 / 2) + 2 * Real.pi := by ring

theorem periodic_flatNear : Function.Periodic flatNear 1 := fun s ↦ by
  unfold flatNear
  rw [angle_add_one, Real.cos_add_two_pi]

theorem periodic_flatSaw : Function.Periodic flatSaw 1 := fun s ↦ by
  unfold flatSaw
  rw [angle_add_one, Real.cos_add_two_pi, Real.sin_add_two_pi]

theorem flatNear_nonneg (s : ℝ) : 0 ≤ flatNear s := Real.smoothTransition.nonneg _

theorem flatNear_le_one (s : ℝ) : flatNear s ≤ 1 := Real.smoothTransition.le_one _

private theorem cos_angle_ge {s r : ℝ} (h : |s - 1 / 2| ≤ r) :
    1 - 32 * r ^ 2 ≤ Real.cos (2 * Real.pi * (s - 1 / 2)) := by
  have h₁ := Real.one_sub_sq_div_two_le_cos (x := 2 * Real.pi * (s - 1 / 2))
  have h₂ : (s - 1 / 2) ^ 2 ≤ r ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h 2
  have h₃ : Real.pi ^ 2 ≤ 16 := by
    have h₅ := pow_le_pow_left₀ Real.pi_pos.le Real.pi_le_four 2
    norm_num at h₅ ⊢
    linarith only [h₅]
  have h₆ := mul_le_mul h₃ h₂ (sq_nonneg _) (by norm_num)
  have e : (2 * Real.pi * (s - 1 / 2)) ^ 2 / 2 = 2 * (Real.pi ^ 2 * (s - 1 / 2) ^ 2) := by ring
  rw [e] at h₁
  linarith only [h₁, h₆]

theorem flatNear_eq_one {s : ℝ} (h : |s - 1 / 2| ≤ 1 / 16) : flatNear s = 1 := by
  have h₁ := cos_angle_ge h
  refine Real.smoothTransition.one_of_one_le ?_
  norm_num at h₁
  linarith only [h₁]

theorem flatSaw_eq {s : ℝ} (h : |s - 1 / 2| ≤ 1 / 8) : flatSaw s = s - 1 / 2 := by
  have h₁ := cos_angle_ge h
  norm_num at h₁
  have hu := abs_le.mp h
  have hpi := Real.pi_pos
  unfold flatSaw
  rw [Real.smoothTransition.one_of_one_le (by linarith only [h₁]), one_mul,
    flatFloor_eq (by norm_num) (by linarith only [h₁]), ← Real.tan_eq_sin_div_cos,
    Real.arctan_tan (by nlinarith only [hu.1, hpi]) (by nlinarith only [hu.2, hpi])]
  field_simp

/-- In the unit interval the cutoff vanishes away from `1 / 2`. -/
theorem abs_sub_half_lt {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (h : flatNear s ≠ 0) :
    |s - 1 / 2| < 1 / 8 := by
  by_contra hlt
  push Not at hlt
  refine h (Real.smoothTransition.zero_of_nonpos ?_)
  have hpi := Real.pi_pos
  have habs : |s - 1 / 2| ≤ 1 / 2 := abs_le.mpr ⟨by linarith only [hs.1], by linarith only [hs.2]⟩
  have e : Real.cos (2 * Real.pi * (s - 1 / 2)) = Real.cos (2 * Real.pi * |s - 1 / 2|) := by
    have e₁ : 2 * Real.pi * |s - 1 / 2| = |2 * Real.pi * (s - 1 / 2)| := by
      rw [abs_mul, abs_of_pos Real.two_pi_pos]
    rw [e₁, Real.cos_abs]
  have h₁ : Real.cos (2 * Real.pi * |s - 1 / 2|) ≤ Real.cos (Real.pi / 4) := by
    refine Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) ?_ ?_
    · nlinarith only [habs, hpi]
    · nlinarith only [hlt, hpi]
  rw [Real.cos_pi_div_four] at h₁
  have h₂ : √2 / 2 ≤ 3 / 4 := by
    have : √2 ≤ 3 / 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    linarith only [this]
  rw [e]
  linarith only [h₁, h₂]

/-- The derivative of the weight function is nonnegative and vanishes where the
function vanishes. -/
theorem deriv_smoothTransition_nonneg (r : ℝ) : 0 ≤ deriv Real.smoothTransition r := by
  have h := Real.smoothTransition.monotone
  exact h.deriv_nonneg

theorem deriv_smoothTransition_eq_zero {r : ℝ} (h : r ≤ 0) : deriv Real.smoothTransition r = 0 := by
  refine IsLocalMin.deriv_eq_zero (Filter.Eventually.of_forall fun s ↦ ?_)
  change Real.smoothTransition r ≤ Real.smoothTransition s
  rw [Real.smoothTransition.zero_of_nonpos h]
  exact Real.smoothTransition.nonneg s

end NLW
