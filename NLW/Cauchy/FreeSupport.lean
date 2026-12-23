module

public import NLW.Cauchy.IntegralForm
import Mathlib.Analysis.Calculus.FDeriv.Const

/-! # Support of the free wave and boundedness of its initial data -/

public section

open MeasureTheory Metric
open scoped ContDiff

namespace NLW

/-- Smooth compactly supported data give a free wave that vanishes outside the
initial ball expanded by `|t|`, for every signed time `t`. -/
theorem exists_freeWave_eq_zero_of_add_abs_lt_norm {u₀ u₁ : Space → ℝ}
    (hu₀ : ContDiff ℝ ∞ u₀) (hu₁ : ContDiff ℝ ∞ u₁)
    (hs₀ : HasCompactSupport u₀) (hs₁ : HasCompactSupport u₁) :
    ∃ R > 0, ∀ (t : ℝ) (x : Space), R + |t| < ‖x‖ → freeWave u₀ u₁ t x = 0 := by
  have hcompact : IsCompact (tsupport u₀ ∪ tsupport u₁) := hs₀.union hs₁
  obtain ⟨R, hR, hball⟩ := hcompact.isBounded.subset_ball_lt 0 (0 : Space)
  have hball₀ : tsupport u₀ ⊆ ball (0 : Space) R := Set.subset_union_left.trans hball
  have hball₁ : tsupport u₁ ⊆ ball (0 : Space) R := Set.subset_union_right.trans hball
  have hballD : tsupport (fderiv ℝ u₀) ⊆ ball (0 : Space) R :=
    (tsupport_fderiv_subset ℝ).trans hball₀
  refine ⟨R, hR, fun t x hx => ?_⟩
  rw [freeWave_eq_sphere_integral hu₀ hu₁]
  apply integral_eq_zero_of_ae
  refine Filter.Eventually.of_forall fun η => ?_
  let y : Space := x + t • (η : Space)
  have hη : ‖(η : Space)‖ = 1 := mem_sphere_zero_iff_norm.mp η.property
  have hnorm : ‖x‖ ≤ ‖y‖ + |t| := by
    have h := norm_sub_le y (t • (η : Space))
    simpa only [y, add_sub_cancel_right, norm_smul, Real.norm_eq_abs, hη, mul_one] using h
  have hy : y ∉ ball (0 : Space) R := by
    intro hy
    have hyR : ‖y‖ < R := by simpa only [mem_ball, dist_zero_right] using hy
    exact (not_lt_of_ge hnorm) ((add_lt_add_left hyR |t|).trans hx)
  have hzero₀ : u₀ y = 0 := by
    by_contra hne
    exact hy (hball₀ (subset_tsupport u₀ hne))
  have hzero₁ : u₁ y = 0 := by
    by_contra hne
    exact hy (hball₁ (subset_tsupport u₁ hne))
  have hzeroD : fderiv ℝ u₀ y = 0 := by
    by_contra hne
    exact hy (hballD (subset_tsupport (fderiv ℝ u₀) hne))
  change u₀ y + t * fderiv ℝ u₀ y (η : Space) + t * u₁ y = 0
  simp only [hzero₀, hzeroD, zero_apply, mul_zero, add_zero, hzero₁]

/-- A continuous compactly supported real-valued datum has a global absolute bound. -/
theorem exists_nonneg_bound_abs_of_hasCompactSupport {u₀ : Space → ℝ}
    (hu₀ : Continuous u₀) (hs₀ : HasCompactSupport u₀) :
    ∃ M ≥ 0, ∀ x : Space, |u₀ x| ≤ M := by
  have hcompact : IsCompact (u₀ '' tsupport u₀) := IsCompact.image hs₀ hu₀
  obtain ⟨M, hM, hball⟩ := hcompact.isBounded.subset_ball_lt 0 (0 : ℝ)
  refine ⟨M, hM.le, fun x => ?_⟩
  by_cases hx : x ∈ tsupport u₀
  · have hmem := hball (Set.mem_image_of_mem u₀ hx)
    exact le_of_lt (by simpa only [mem_ball, dist_zero_right, Real.norm_eq_abs] using hmem)
  · have hzero : u₀ x = 0 := by
      by_contra hne
      exact hx (subset_tsupport u₀ hne)
    simpa only [hzero, abs_zero] using hM.le

end NLW

end
