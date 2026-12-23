module

public import NLW.Statement
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Tactic.NormNum

/-! # Fixed smooth cutoffs for dyadic localization -/

public section

open scoped ContDiff SchwartzMap

namespace NLW

private noncomputable def dyadicInnerBump : ContDiffBump (0 : Space) :=
  ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩

private noncomputable def dyadicOuterBump : ContDiffBump (0 : Space) :=
  ⟨2, 4, by norm_num, by norm_num⟩

private noncomputable def dyadicLowBump : ContDiffBump (0 : Space) :=
  ⟨4, 8, by norm_num, by norm_num⟩

/-- The fixed annular cutoff is the outer bump times the complement of the inner bump. -/
noncomputable def dyadicCutoff (ξ : Space) : ℝ := dyadicOuterBump ξ * (1 - dyadicInnerBump ξ)

/-- The fixed low-frequency cutoff is one on the closed ball of radius four. -/
noncomputable def dyadicLowCutoff : Space → ℝ := dyadicLowBump

/-- The annular cutoff is smooth on all of `Space`. -/
theorem contDiff_dyadicCutoff : ContDiff ℝ ∞ dyadicCutoff :=
  dyadicOuterBump.contDiff.mul (contDiff_const.sub dyadicInnerBump.contDiff)

/-- The ball cutoff is smooth on all of `Space`. -/
theorem contDiff_dyadicLowCutoff : ContDiff ℝ ∞ dyadicLowCutoff :=
  dyadicLowBump.contDiff

/-- The annular cutoff takes values in the closed unit interval. -/
theorem dyadicCutoff_mem_Icc (ξ : Space) : dyadicCutoff ξ ∈ Set.Icc (0 : ℝ) 1 := by
  have h : 0 ≤ 1 - dyadicInnerBump ξ := sub_nonneg.mpr dyadicInnerBump.le_one
  refine ⟨mul_nonneg dyadicOuterBump.nonneg h, ?_⟩
  calc
    dyadicCutoff ξ = dyadicOuterBump ξ * (1 - dyadicInnerBump ξ) := by rw [dyadicCutoff]
    _ ≤ 1 * (1 - dyadicInnerBump ξ) := mul_le_mul_of_nonneg_right dyadicOuterBump.le_one h
    _ = 1 - dyadicInnerBump ξ := one_mul _
    _ ≤ 1 := sub_le_self _ dyadicInnerBump.nonneg

/-- The ball cutoff takes values in the closed unit interval. -/
theorem dyadicLowCutoff_mem_Icc (ξ : Space) : dyadicLowCutoff ξ ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨dyadicLowBump.nonneg, dyadicLowBump.le_one⟩

/-- The annular cutoff is one at every radius in `[1/4, 2]`, including both endpoints. -/
theorem dyadicCutoff_eq_one {ξ : Space} (hinner : (1 : ℝ) / 4 ≤ ‖ξ‖)
    (houter : ‖ξ‖ ≤ 2) : dyadicCutoff ξ = 1 := by
  have hi : dyadicInnerBump ξ = 0 := dyadicInnerBump.zero_of_le_dist (by
    change (1 : ℝ) / 4 ≤ dist ξ 0
    simpa only [dist_zero_right] using hinner)
  have ho : dyadicOuterBump ξ = 1 := dyadicOuterBump.one_of_mem_closedBall (by
    change ξ ∈ Metric.closedBall (0 : Space) 2
    simpa only [Metric.mem_closedBall, dist_zero_right] using houter)
  rw [dyadicCutoff, hi, ho, sub_zero, mul_one]

/-- The annular cutoff vanishes through radius `1/8` and from radius `4` onward. -/
theorem dyadicCutoff_eq_zero {ξ : Space} (hξ : ‖ξ‖ ≤ (1 : ℝ) / 8 ∨ 4 ≤ ‖ξ‖) :
    dyadicCutoff ξ = 0 := by
  rcases hξ with hi | ho
  · have h : dyadicInnerBump ξ = 1 := dyadicInnerBump.one_of_mem_closedBall (by
      change ξ ∈ Metric.closedBall (0 : Space) (1 / 8)
      simpa only [Metric.mem_closedBall, dist_zero_right] using hi)
    rw [dyadicCutoff, h, sub_self, mul_zero]
  · have h : dyadicOuterBump ξ = 0 := dyadicOuterBump.zero_of_le_dist (by
      change 4 ≤ dist ξ 0
      simpa only [dist_zero_right] using ho)
    rw [dyadicCutoff, h, zero_mul]

/-- The ball cutoff is one through radius four. -/
theorem dyadicLowCutoff_eq_one {ξ : Space} (hξ : ‖ξ‖ ≤ 4) : dyadicLowCutoff ξ = 1 :=
  dyadicLowBump.one_of_mem_closedBall (by
    change ξ ∈ Metric.closedBall (0 : Space) 4
    simpa only [Metric.mem_closedBall, dist_zero_right] using hξ)

/-- The ball cutoff vanishes from radius eight onward. -/
theorem dyadicLowCutoff_eq_zero {ξ : Space} (hξ : 8 ≤ ‖ξ‖) : dyadicLowCutoff ξ = 0 :=
  dyadicLowBump.zero_of_le_dist (by
    change 8 ≤ dist ξ 0
    simpa only [dist_zero_right] using hξ)

/-- The topological support of the annular cutoff lies in the closed annulus `[1/8, 4]`. -/
theorem tsupport_dyadicCutoff_subset :
    tsupport dyadicCutoff ⊆ {ξ : Space | (1 : ℝ) / 8 ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ 4} := by
  apply closure_minimal _ ((isClosed_le continuous_const continuous_norm).inter
    (isClosed_le continuous_norm continuous_const))
  intro ξ hξ
  have hne : dyadicCutoff ξ ≠ 0 := hξ
  exact ⟨le_of_lt (lt_of_not_ge fun h => hne (dyadicCutoff_eq_zero (Or.inl h))),
    le_of_lt (lt_of_not_ge fun h => hne (dyadicCutoff_eq_zero (Or.inr h)))⟩

/-- The topological support of the ball cutoff is the closed ball of radius eight. -/
theorem tsupport_dyadicLowCutoff : tsupport dyadicLowCutoff = Metric.closedBall (0 : Space) 8 := by
  unfold dyadicLowCutoff
  exact dyadicLowBump.tsupport_eq

/-- The annular cutoff has compact support. -/
theorem hasCompactSupport_dyadicCutoff : HasCompactSupport dyadicCutoff := by
  change HasCompactSupport
    ((dyadicOuterBump : Space → ℝ) * fun ξ => 1 - dyadicInnerBump ξ)
  exact dyadicOuterBump.hasCompactSupport.mul_right

/-- The ball cutoff has compact support. -/
theorem hasCompactSupport_dyadicLowCutoff : HasCompactSupport dyadicLowCutoff :=
  dyadicLowBump.hasCompactSupport

/-- The annular cutoff as a real Schwartz function. -/
noncomputable def dyadicCutoffSchwartz : 𝓢(Space, ℝ) :=
  hasCompactSupport_dyadicCutoff.toSchwartzMap contDiff_dyadicCutoff

/-- The ball cutoff as a real Schwartz function. -/
noncomputable def dyadicLowCutoffSchwartz : 𝓢(Space, ℝ) :=
  hasCompactSupport_dyadicLowCutoff.toSchwartzMap contDiff_dyadicLowCutoff

/-- The Schwartz packaging preserves the annular cutoff pointwise. -/
@[simp] theorem dyadicCutoffSchwartz_apply (ξ : Space) :
    dyadicCutoffSchwartz ξ = dyadicCutoff ξ := by
  unfold dyadicCutoffSchwartz
  rfl

/-- The Schwartz packaging preserves the ball cutoff pointwise. -/
@[simp] theorem dyadicLowCutoffSchwartz_apply (ξ : Space) :
    dyadicLowCutoffSchwartz ξ = dyadicLowCutoff ξ := by
  unfold dyadicLowCutoffSchwartz
  rfl

end NLW

end
