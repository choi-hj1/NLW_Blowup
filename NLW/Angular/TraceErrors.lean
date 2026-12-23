module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Short-interval heat trace error

The scales and the endpoint estimate for the slowly varying mean in Appendix B.3.
-/

public section

namespace NLW

/-- The angular scales are ordered, the initial point lies in `[0, 1]`,
and the square of the long scale is at least one. -/
theorem trace_scales_bounds {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) :
    let D := ε ^ (-1 / 256 : ℝ)
    let D₁ := ε ^ (-1 / 128 : ℝ)
    let b := D₁ ^ 2
    let a := 1 - ε ^ (1 / 8 : ℝ)
    1 ≤ D ∧ D ≤ D₁ ∧ 0 ≤ a ∧ a ≤ 1 ∧ 1 ≤ b := by
  intro D D₁ b a
  have hD : 1 ≤ D :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hε hε₁ (by norm_num)
  have hDD₁ : D ≤ D₁ :=
    Real.rpow_le_rpow_of_exponent_ge hε hε₁ (by norm_num)
  have ha₀ : 0 ≤ a :=
    sub_nonneg.mpr (Real.rpow_le_one hε.le hε₁ (by norm_num))
  have ha₁ : a ≤ 1 := sub_le_self _ (Real.rpow_nonneg hε.le _)
  exact ⟨hD, hDD₁, ha₀, ha₁, one_le_pow₀ (hD.trans hDD₁)⟩

/-- The two initial trace errors and the length of the evolution interval
are exact positive powers of the small parameter. -/
theorem trace_error_scales {ε : ℝ} (hε : 0 < ε) :
    let D := ε ^ (-1 / 256 : ℝ)
    let D₁ := ε ^ (-1 / 128 : ℝ)
    let b := D₁ ^ 2
    let a := 1 - ε ^ (1 / 8 : ℝ)
    D / D₁ = ε ^ (1 / 256 : ℝ) ∧
      b⁻¹ = ε ^ (1 / 64 : ℝ) ∧ 1 - a = ε ^ (1 / 8 : ℝ) := by
  dsimp only
  refine ⟨?_, ?_, sub_sub_cancel _ _⟩
  · rw [← Real.rpow_sub hε]
    norm_num
  · rw [← Real.rpow_two, ← Real.rpow_mul hε.le, ← Real.rpow_neg hε.le]
    norm_num

/-- A bounded derivative within the short evolution interval transports
the initial trace estimate to one with constant `3 * C`. -/
theorem abs_trace_error_at_one_le {ε C F : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1)
    {g g' : ℝ → ℝ} :
    let D := ε ^ (-1 / 256 : ℝ)
    let D₁ := ε ^ (-1 / 128 : ℝ)
    let b := D₁ ^ 2
    let a := 1 - ε ^ (1 / 8 : ℝ)
    (∀ x ∈ Set.Icc a 1, HasDerivWithinAt g (g' x) (Set.Icc a 1) x) →
    (∀ x ∈ Set.Icc a 1, |g' x| ≤ C) →
    |g a - F| ≤ C * (D / D₁ + b⁻¹) →
    |g 1 - F| ≤ 3 * C * ε ^ (1 / 256 : ℝ) := by
  intro D D₁ b a hg hbound hinitial
  have ha : a ≤ 1 := (trace_scales_bounds hε hε₁).2.2.2.1
  have hC : 0 ≤ C := (abs_nonneg _).trans (hbound 1 ⟨ha, le_rfl⟩)
  obtain ⟨hratio, hinv, hlength⟩ := trace_error_scales hε
  change D / D₁ = ε ^ (1 / 256 : ℝ) at hratio
  change b⁻¹ = ε ^ (1 / 64 : ℝ) at hinv
  change 1 - a = ε ^ (1 / 8 : ℝ) at hlength
  have hmove : |g 1 - g a| ≤ C * (1 - a) := by
    simpa only [Real.norm_eq_abs] using
      norm_image_sub_le_of_norm_deriv_le_segment' hg
        (fun x hx => by
          rw [Real.norm_eq_abs]
          exact hbound x (Set.Ico_subset_Icc_self hx)) 1 ⟨ha, le_rfl⟩
  have hinv_le : b⁻¹ ≤ ε ^ (1 / 256 : ℝ) := by
    rw [hinv]
    exact Real.rpow_le_rpow_of_exponent_ge hε hε₁ (by norm_num)
  have hlength_le : 1 - a ≤ ε ^ (1 / 256 : ℝ) := by
    rw [hlength]
    exact Real.rpow_le_rpow_of_exponent_ge hε hε₁ (by norm_num)
  calc
    |g 1 - F| ≤ |g 1 - g a| + |g a - F| := abs_sub_le _ _ _
    _ ≤ C * (1 - a) + C * (D / D₁ + b⁻¹) := add_le_add hmove hinitial
    _ ≤ C * ε ^ (1 / 256 : ℝ) + C * (ε ^ (1 / 256 : ℝ) + ε ^ (1 / 256 : ℝ)) :=
      add_le_add (mul_le_mul_of_nonneg_left hlength_le hC)
        (mul_le_mul_of_nonneg_left (add_le_add hratio.le hinv_le) hC)
    _ = 3 * C * ε ^ (1 / 256 : ℝ) := by ring

end NLW
