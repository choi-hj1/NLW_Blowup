module

public import NLW.Statement
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import NLW.Scalar.WeylShift
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.Abel

/-! # Second-order freezing under an even window

Reflection cancels the linear Taylor term. The mass deficit contributes a separate
error at the center, and the weighted Taylor remainder is Bochner integrable.
-/

public section

namespace NLW

open MeasureTheory Set

/-- A continuous window supported in the closed unit ball makes every continuous
complex-valued integrand Bochner integrable after weighting. -/
theorem integrable_window_smul {W : Space → ℝ} (hW : Continuous W)
    (hSupport : Function.support W ⊆ Metric.closedBall 0 1)
    {f : Space → ℂ} (hf : Continuous f) :
    Integrable (fun t ↦ W t • f t) := by
  have hCompact : HasCompactSupport W :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 1) hSupport
  exact (hW.smul hf).integrable_of_hasCompactSupport hCompact.smul_right

/-- An even real weight cancels a real-linear complex-valued moment. -/
theorem integral_window_smul_linear_eq_zero {W : Space → ℝ}
    (hEven : ∀ t, W (-t) = W t) (L : Space →L[ℝ] ℂ) :
    (∫ t, W t • L t) = 0 := by
  have h : (∫ t, W t • L t) = -(∫ t, W t • L t) := by
    calc
      _ = ∫ t, W (-t) • L (-t) := by
        symm
        simpa only [neg_one_smul, abs_inv, abs_pow, abs_neg, abs_one, one_pow, inv_one, one_smul]
          using Measure.integral_comp_smul volume (fun t ↦ W t • L t) (-1)
      _ = _ := by simp only [hEven, map_neg, smul_neg, integral_neg]
  exact CharZero.eq_neg_self_iff.mp h

/-- Two segment increment estimates give a quadratic Taylor bound under twice
Fréchet differentiability. -/
private theorem norm_window_taylor_remainder_le {q : Space → ℂ}
    (hq : Differentiable ℝ q) (hq₂ : Differentiable ℝ (fderiv ℝ q))
    {B : ℝ} (hB : ∀ x, ‖fderiv ℝ (fderiv ℝ q) x‖ ≤ B) (m v : Space) :
    ‖q (m + v) - q m - fderiv ℝ q m v‖ ≤ B * ‖v‖ ^ 2 := by
  have hB₀ : 0 ≤ B := (norm_nonneg (fderiv ℝ (fderiv ℝ q) m)).trans (hB m)
  let L := fderiv ℝ q m
  have hrem (x : Space) :
      HasFDerivAt (fun y ↦ q y - L y) (fderiv ℝ q x - L) x :=
    (hq x).hasFDerivAt.sub L.hasFDerivAt
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (fun y ↦ q y - L y) (m + t • v)‖ ≤ B * ‖v‖ := by
    intro t ht
    rw [(hrem (m + t • v)).fderiv]
    calc
      _ ≤ B * ‖t • v‖ :=
        norm_sub_le_of_segment_fderiv_bound hq₂ m (t • v) (fun s _ ↦ hB _)
      _ ≤ B * ‖v‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
        exact mul_le_mul_of_nonneg_left
          (mul_le_of_le_one_left (norm_nonneg v) ht.2) hB₀
  have h := norm_sub_le_of_segment_fderiv_bound
    (fun x ↦ (hrem x).differentiableAt) m v hseg
  change ‖q (m + v) - L (m + v) - (q m - L m)‖ ≤ _ at h
  rw [map_add, show q (m + v) - (L m + L v) - (q m - L m) =
    q (m + v) - q m - L v by abel] at h
  simpa only [pow_two, ← mul_assoc] using h

/-- Freezing a twice Fréchet-differentiable complex symbol at the center of an even,
nonnegative window costs at most the mass deficit times the symbol bound plus the
second-derivative bound times the square of the displacement scale. -/
theorem norm_sub_window_integral_le {W : Space → ℝ} {q : Space → ℂ}
    (hW : Continuous W) (hEven : ∀ t, W (-t) = W t) (hNonneg : ∀ t, 0 ≤ W t)
    (hSupport : Function.support W ⊆ Metric.closedBall 0 1)
    (hq : Differentiable ℝ q) (hq₂ : Differentiable ℝ (fderiv ℝ q))
    (m : Space) (δ : ℝ) {A B E : ℝ}
    (hA : ∀ x, ‖q x‖ ≤ A) (hB : ∀ x, ‖fderiv ℝ (fderiv ℝ q) x‖ ≤ B)
    (hMass₀ : 0 ≤ 1 - (∫ t, W t)) (hMass : 1 - (∫ t, W t) ≤ E) :
    ‖q m - ∫ t, W t • q (m + δ • t)‖ ≤ E * A + B * δ ^ 2 := by
  let L := fderiv ℝ q m
  let R := fun t : Space ↦ q (m + δ • t) - q m - δ • L t
  have hCompact : HasCompactSupport W :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 1) hSupport
  have hWeight : Integrable W := hW.integrable_of_hasCompactSupport hCompact
  have hShift : Continuous (fun t : Space ↦ q (m + δ • t)) :=
    hq.continuous.comp (continuous_const.add (continuous_id.const_smul δ))
  have hIntegral : Integrable (fun t ↦ W t • q (m + δ • t)) :=
    integrable_window_smul hW hSupport hShift
  have hLinear : Integrable (fun t ↦ W t • (δ • L t)) :=
    integrable_window_smul hW hSupport (L.continuous.const_smul δ)
  have hRemainder : Integrable (fun t ↦ W t • R t) :=
    integrable_window_smul hW hSupport
      ((hShift.sub continuous_const).sub (L.continuous.const_smul δ))
  have hCancel : (∫ t, W t • (δ • L t)) = 0 := by
    calc
      _ = ∫ t, δ • (W t • L t) := integral_congr_ae
        (Filter.Eventually.of_forall fun t ↦ smul_comm (W t) δ (L t))
      _ = 0 := by rw [integral_smul, integral_window_smul_linear_eq_zero hEven L, smul_zero]
  have hExpand : (∫ t, W t • R t) =
      (∫ t, W t • q (m + δ • t)) - (∫ t, W t) • q m := by
    have hConstant : Integrable (fun t ↦ W t • q m) := hWeight.smul_const (q m)
    have hCentered : Integrable (fun t ↦ W t • q (m + δ • t) - W t • q m) :=
      hIntegral.sub hConstant
    simp only [R, smul_sub]
    rw [integral_sub hCentered hLinear, integral_sub hIntegral hConstant,
      integral_smul_const, hCancel, sub_zero]
  have hB₀ : 0 ≤ B := (norm_nonneg (fderiv ℝ (fderiv ℝ q) m)).trans (hB m)
  have hPoint (t : Space) : ‖W t • R t‖ ≤ (B * δ ^ 2) * W t := by
    by_cases ht : t ∈ Metric.closedBall (0 : Space) 1
    · have htNorm : ‖t‖ ≤ 1 := mem_closedBall_zero_iff.mp ht
      have htScale : ‖δ • t‖ ≤ |δ| := by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_of_le_one_right (abs_nonneg δ) htNorm
      have htSquare : ‖δ • t‖ ^ 2 ≤ δ ^ 2 := by
        rw [← sq_abs δ]
        exact pow_le_pow_left₀ (norm_nonneg _) htScale 2
      have hTaylor : ‖R t‖ ≤ B * ‖δ • t‖ ^ 2 := by
        simpa only [R, L, map_smul] using
          norm_window_taylor_remainder_le hq hq₂ hB m (δ • t)
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hNonneg t), mul_comm (B * δ ^ 2)]
      exact mul_le_mul_of_nonneg_left
        (hTaylor.trans (mul_le_mul_of_nonneg_left htSquare hB₀)) (hNonneg t)
    · have hZero : W t = 0 := by
        by_contra hn
        exact ht (hSupport hn)
      simp only [hZero, zero_smul, norm_zero, mul_zero, le_refl]
  have hR : ‖∫ t, W t • R t‖ ≤ B * δ ^ 2 := calc
    _ ≤ ∫ t, ‖W t • R t‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ t, (B * δ ^ 2) * W t :=
      integral_mono hRemainder.norm (hWeight.const_mul _) hPoint
    _ = (B * δ ^ 2) * ∫ t, W t := integral_const_mul _ _
    _ ≤ B * δ ^ 2 :=
      mul_le_of_le_one_right (mul_nonneg hB₀ (sq_nonneg δ)) (sub_nonneg.mp hMass₀)
  have hCenter : ‖(1 - (∫ t, W t)) • q m‖ ≤ E * A := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hMass₀]
    exact mul_le_mul hMass (hA m) (norm_nonneg _) (hMass₀.trans hMass)
  have hDecompose : q m - (∫ t, W t • q (m + δ • t)) =
      (1 - (∫ t, W t)) • q m - (∫ t, W t • R t) := by
    rw [hExpand, sub_smul, one_smul]
    abel
  rw [hDecompose]
  exact (norm_sub_le _ _).trans (add_le_add hCenter hR)

end NLW
