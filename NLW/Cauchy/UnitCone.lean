module

public import NLW.Statement
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Ring

/-! # The compact unit backward cone and its spherical sampling map -/

public section

noncomputable section

namespace NLW

/-- The backward cone with tip `(1, 0)`, truncated at time zero. -/
abbrev UnitCone := {z : ℝ × Space // 0 ≤ z.1 ∧ z.1 ≤ 1 ∧ ‖z.2‖ ≤ 1 - z.1}

/-- The unit cone is a closed subset of the product of the unit time interval and unit ball. -/
instance instCompactSpaceUnitCone : CompactSpace UnitCone := by
  refine (isCompact_iff_compactSpace
    (s := {z : ℝ × Space | 0 ≤ z.1 ∧ z.1 ≤ 1 ∧ ‖z.2‖ ≤ 1 - z.1})).mp ?_
  have ht : IsCompact (Set.Icc (0 : ℝ) 1) := isCompact_Icc
  refine (ht.prod (isCompact_closedBall (0 : Space) 1)).of_isClosed_subset ?_ ?_
  · have ht₀ : IsClosed {z : ℝ × Space | 0 ≤ z.1} :=
      isClosed_le continuous_const continuous_fst
    have ht₁ : IsClosed {z : ℝ × Space | z.1 ≤ 1} :=
      isClosed_le continuous_fst continuous_const
    have hx : IsClosed {z : ℝ × Space | ‖z.2‖ ≤ 1 - z.1} :=
      isClosed_le continuous_snd.norm (continuous_const.sub continuous_fst)
    exact ht₀.inter (ht₁.inter hx)
  · intro z hz
    exact ⟨⟨hz.1, hz.2.1⟩, mem_closedBall_zero_iff.mpr
      (hz.2.2.trans (sub_le_self _ hz.1))⟩

/-- The sample at time fraction `s` on the backward light ray from `z` in direction `ω`. -/
@[expose] def coneSample (z : UnitCone) (s : Set.Icc (0 : ℝ) 1)
    (ω : Metric.sphere (0 : Space) 1) :
    UnitCone := by
  refine ⟨⟨(s : ℝ) * z.val.1, z.val.2 + ((1 - (s : ℝ)) * z.val.1) • (ω : Space)⟩,
    mul_nonneg s.property.1 z.property.1, ?_, ?_⟩
  · have h := mul_le_mul_of_nonneg_right s.property.2 z.property.1
    rw [one_mul] at h
    exact h.trans z.property.2.1
  · have hr : 0 ≤ (1 - (s : ℝ)) * z.val.1 :=
      mul_nonneg (sub_nonneg.mpr s.property.2) z.property.1
    have hω : ‖(ω : Space)‖ = 1 := mem_sphere_zero_iff_norm.mp ω.property
    calc
      ‖z.val.2 + ((1 - (s : ℝ)) * z.val.1) • (ω : Space)‖
          ≤ ‖z.val.2‖ + ‖((1 - (s : ℝ)) * z.val.1) • (ω : Space)‖ := norm_add_le _ _
      _ ≤ (1 - z.val.1) + (1 - (s : ℝ)) * z.val.1 := by
        rw [norm_smul, Real.norm_of_nonneg hr, hω, mul_one]
        exact add_le_add_left z.property.2.2 _
      _ = 1 - (s : ℝ) * z.val.1 := by ring

/-- The time coordinate of a cone sample. -/
@[simp] theorem coneSample_fst (z : UnitCone) (s : Set.Icc (0 : ℝ) 1)
    (ω : Metric.sphere (0 : Space) 1) :
    (coneSample z s ω).val.1 = (s : ℝ) * z.val.1 := rfl

/-- The spatial coordinate of a cone sample. -/
@[simp] theorem coneSample_snd (z : UnitCone) (s : Set.Icc (0 : ℝ) 1)
    (ω : Metric.sphere (0 : Space) 1) :
    (coneSample z s ω).val.2 = z.val.2 + ((1 - (s : ℝ)) * z.val.1) • (ω : Space) := rfl

/-- Cone sampling is jointly continuous in the base point, time fraction, and direction. -/
theorem continuous_coneSample :
    Continuous (fun p : UnitCone × Set.Icc (0 : ℝ) 1 × Metric.sphere (0 : Space) 1 ↦
      coneSample p.1 p.2.1 p.2.2) := by
  unfold coneSample
  apply Continuous.subtype_mk
  fun_prop

/-- The tip of the unit backward cone. -/
@[expose] def coneTip : UnitCone := ⟨(1, 0), by simp⟩

end NLW
