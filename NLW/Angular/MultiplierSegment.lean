module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Convolution

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Segment estimates for a spatial multiplier difference -/

public section

open MeasureTheory
open scoped Convolution

namespace NLW

variable {E : Type*} [NormedAddCommGroup E]

local notation "W[" x "]" => (1 + ‖x‖)

private theorem one_add_norm_le_mul (x y : E) (h : ‖x‖ ≤ ‖y‖) (z : E) :
    W[z + x] ≤ W[z] * W[y] := by
  calc
    W[z + x] ≤ 1 + (‖z‖ + ‖x‖) := add_le_add_right (norm_add_le z x) 1
    _ ≤ 1 + (‖z‖ + ‖y‖) := add_le_add_right (add_le_add_right h _) _
    _ ≤ _ := by
      nlinarith only [mul_nonneg (norm_nonneg z) (norm_nonneg y)]

private theorem one_add_norm_pos (x : E) : 0 < W[x] :=
  add_pos_of_pos_of_nonneg zero_lt_one (norm_nonneg x)

variable [NormedSpace ℝ E] {A : E → ℂ} {C : ℝ} {m : ℕ}

/-- A symbol with derivative decay of order `m` has the indicated difference bound
with the same constant, by the mean value estimate on the joining segment. -/
theorem norm_multiplier_sub_le (hA : Differentiable ℝ A)
    (hDA : ∀ z, ‖fderiv ℝ A z‖ ≤ C / W[z] ^ m) (ζ η : E) :
    ‖A (ζ + η) - A ζ‖ ≤ C * ‖η‖ * W[ζ] ^ (-(m : ℤ)) * W[η] ^ m := by
  have hC : 0 ≤ C := by simpa using (norm_nonneg _).trans (hDA 0)
  have hsegment (z : E) (hz : z ∈ segment ℝ ζ (ζ + η)) :
      ‖fderiv ℝ A z‖ ≤ C / W[ζ] ^ m * W[η] ^ m := by
    rw [segment_eq_image'] at hz
    obtain ⟨t, ht, rfl⟩ := hz
    rw [add_sub_cancel_left]
    have htη : ‖-(t • η)‖ ≤ ‖η‖ := by
      rw [norm_neg, norm_smul, Real.norm_of_nonneg ht.1]
      exact mul_le_of_le_one_left (norm_nonneg _) ht.2
    have hw : W[ζ] ≤ W[ζ + t • η] * W[η] := by
      simpa only [add_neg_cancel_right] using one_add_norm_le_mul _ _ htη (ζ + t • η)
    have hp := pow_le_pow_left₀ (one_add_norm_pos ζ).le hw m
    rw [mul_pow] at hp
    refine (hDA _).trans ?_
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (pow_pos (one_add_norm_pos _) _)
      (pow_pos (one_add_norm_pos _) _)]
    calc
      C * W[ζ] ^ m ≤ C * (W[ζ + t • η] ^ m * W[η] ^ m) :=
        mul_le_mul_of_nonneg_left hp hC
      _ = _ := by ring
  have h := Convex.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ ↦ hA z) hsegment (convex_segment ζ (ζ + η))
    (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
  rw [add_sub_cancel_left] at h
  calc
    _ ≤ (C / W[ζ] ^ m * W[η] ^ m) * ‖η‖ := h
    _ = _ := by rw [zpow_neg, zpow_natCast, div_eq_mul_inv]; ring

omit [NormedSpace ℝ E] in
private theorem one_add_norm_add_zpow_le (ζ η : E) (k : ℤ) :
    W[ζ + η] ^ k ≤ W[ζ] ^ k * W[η] ^ k.natAbs := by
  by_cases hk : 0 ≤ k
  · rw [← zpow_natCast, Int.natAbs_of_nonneg hk, ← mul_zpow]
    exact zpow_le_zpow_left₀ hk (one_add_norm_pos _).le
      (one_add_norm_le_mul η η le_rfl ζ)
  · have hk' : k ≤ 0 := le_of_not_ge hk
    rw [zpow_eq_inv_pow_natAbs _ hk', zpow_eq_inv_pow_natAbs _ hk', ← mul_pow]
    refine pow_le_pow_left₀ (inv_nonneg.mpr (one_add_norm_pos _).le) ?_ _
    rw [← div_eq_inv_mul, le_div_iff₀ (one_add_norm_pos _),
      ← div_eq_inv_mul, div_le_iff₀ (one_add_norm_pos _)]
    have hw := one_add_norm_le_mul (-η) η (norm_neg η).le (ζ + η)
    simpa only [add_neg_cancel_right, mul_comm] using hw

/-- Inserting the output Sobolev weight of order `u + m` leaves the input weight
of order `u` and costs a shift moment of order `m + 1 + |u + m|`. -/
theorem weighted_norm_multiplier_sub_le (hA : Differentiable ℝ A)
    (hDA : ∀ z, ‖fderiv ℝ A z‖ ≤ C / W[z] ^ m) (u : ℤ) (ζ η : E) :
    W[ζ + η] ^ (u + (m : ℤ)) * ‖A (ζ + η) - A ζ‖ ≤
      C * (W[η] ^ (m + 1 + (u + (m : ℤ)).natAbs) * W[ζ] ^ u) := by
  have hC : 0 ≤ C := by simpa using (norm_nonneg _).trans (hDA 0)
  have hshift : ‖η‖ * W[η] ^ m * W[η] ^ (u + (m : ℤ)).natAbs ≤
      W[η] ^ (m + 1 + (u + (m : ℤ)).natAbs) := by
    rw [pow_add, pow_succ']
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one)
        (pow_nonneg (one_add_norm_pos η).le _)) (pow_nonneg (one_add_norm_pos η).le _)
  calc
    _ ≤ (W[ζ] ^ (u + (m : ℤ)) * W[η] ^ (u + (m : ℤ)).natAbs) *
        (C * ‖η‖ * W[ζ] ^ (-(m : ℤ)) * W[η] ^ m) :=
      mul_le_mul (one_add_norm_add_zpow_le ζ η _) (norm_multiplier_sub_le hA hDA ζ η)
        (norm_nonneg _) (by positivity)
    _ = C * ((‖η‖ * W[η] ^ m * W[η] ^ (u + (m : ℤ)).natAbs) * W[ζ] ^ u) := by
      have hw : W[ζ] ^ (u + (m : ℤ)) * W[ζ] ^ (-(m : ℤ)) = W[ζ] ^ u := by
        rw [← zpow_add₀ (one_add_norm_pos ζ).ne', add_neg_cancel_right]
      rw [← hw]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hshift (zpow_nonneg (one_add_norm_pos ζ).le _)) hC

private theorem norm_multiplier_sub_mul_le (hA : Differentiable ℝ A)
    (hDA : ∀ z, ‖fderiv ℝ A z‖ ≤ C / W[z] ^ m)
    (u : ℤ) (a v : E → ℂ) (ξ η : E) :
    ‖(A ξ - A (ξ - η)) * a η * v (ξ - η)‖ ≤
      C / W[ξ] ^ (u + (m : ℤ)) *
        ((W[η] ^ (m + 1 + (u + (m : ℤ)).natAbs) * ‖a η‖) *
          (W[ξ - η] ^ u * ‖v (ξ - η)‖)) := by
  let K := W[ξ] ^ (u + (m : ℤ))
  have hK : 0 < K := zpow_pos (one_add_norm_pos ξ) _
  rw [Complex.norm_mul, Complex.norm_mul, div_mul_eq_mul_div, le_div_iff₀' hK]
  have h := weighted_norm_multiplier_sub_le hA hDA u (ξ - η) η
  rw [sub_add_cancel] at h
  calc
    _ = (K * ‖A ξ - A (ξ - η)‖) * (‖a η‖ * ‖v (ξ - η)‖) := by ring
    _ ≤ (C * (W[η] ^ (m + 1 + (u + (m : ℤ)).natAbs) * W[ξ - η] ^ u)) *
        (‖a η‖ * ‖v (ξ - η)‖) :=
      mul_le_mul_of_nonneg_right h (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ = _ := by ring

/-- The weighted multiplier-difference integral is bounded by the convolution of
the absolute shift moment of the coefficient and the weighted absolute input. -/
theorem weighted_norm_integral_multiplier_sub_le [MeasurableSpace E]
    (μ : Measure E) (hA : Differentiable ℝ A)
    (hDA : ∀ z, ‖fderiv ℝ A z‖ ≤ C / W[z] ^ m)
    (u : ℤ) (a v : E → ℂ) (ξ : E)
    (hconv : Integrable (fun η ↦
      (W[η] ^ (m + 1 + (u + (m : ℤ)).natAbs) * ‖a η‖) *
        (W[ξ - η] ^ u * ‖v (ξ - η)‖)) μ) :
    W[ξ] ^ (u + (m : ℤ)) * ‖∫ η, (A ξ - A (ξ - η)) * a η * v (ξ - η) ∂μ‖ ≤
      C * (((fun η ↦ W[η] ^ (m + 1 + (u + (m : ℤ)).natAbs) * ‖a η‖) ⋆[
        ContinuousLinearMap.mul ℝ ℝ, μ] (fun ζ ↦ W[ζ] ^ u * ‖v ζ‖)) ξ) := by
  let K := W[ξ] ^ (u + (m : ℤ))
  have hK : 0 < K := zpow_pos (one_add_norm_pos ξ) _
  rw [convolution_mul, ← le_div_iff₀' hK]
  have hfactor (r : ℝ) : C * r / K = C / K * r := by ring
  rw [hfactor, ← integral_const_mul]
  exact norm_integral_le_of_norm_le (hconv.const_mul (C / K))
    (Filter.Eventually.of_forall (norm_multiplier_sub_mul_le hA hDA u a v ξ))

/-- The weighted absolute convolution majorant gives Bochner integrability of the
multiplier-difference integrand when the two inputs are measurable. -/
theorem integrable_multiplier_sub_mul [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) (hA : Differentiable ℝ A)
    (hDA : ∀ z, ‖fderiv ℝ A z‖ ≤ C / W[z] ^ m)
    (u : ℤ) (a v : E → ℂ) (ξ : E) (ha : Measurable a) (hv : Measurable v)
    (hconv : Integrable (fun η ↦
      (W[η] ^ (m + 1 + (u + (m : ℤ)).natAbs) * ‖a η‖) *
        (W[ξ - η] ^ u * ‖v (ξ - η)‖)) μ) :
    Integrable (fun η ↦ (A ξ - A (ξ - η)) * a η * v (ξ - η)) μ := by
  have hshift : Measurable (fun η : E ↦ ξ - η) :=
    (continuous_const.sub continuous_id).measurable
  have hdiff : Measurable (fun η ↦ A ξ - A (ξ - η)) :=
    measurable_const.sub (hA.continuous.measurable.comp hshift)
  exact (hconv.const_mul (C / W[ξ] ^ (u + (m : ℤ)))).mono'
    ((hdiff.mul ha).mul (hv.comp hshift)).aestronglyMeasurable
    (Filter.Eventually.of_forall (norm_multiplier_sub_mul_le hA hDA u a v ξ))

/-- For measurable inputs, the weighted absolute convolution majorant gives both
Bochner integrability and the weighted convolution bound at the output frequency. -/
theorem weighted_norm_integral_multiplier_sub_le_of_measurable
    [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) (hA : Differentiable ℝ A)
    (hDA : ∀ z, ‖fderiv ℝ A z‖ ≤ C / W[z] ^ m)
    (u : ℤ) (a v : E → ℂ) (ξ : E) (ha : Measurable a) (hv : Measurable v)
    (hconv : Integrable (fun η ↦
      (W[η] ^ (m + 1 + (u + (m : ℤ)).natAbs) * ‖a η‖) *
        (W[ξ - η] ^ u * ‖v (ξ - η)‖)) μ) :
    Integrable (fun η ↦ (A ξ - A (ξ - η)) * a η * v (ξ - η)) μ ∧
      W[ξ] ^ (u + (m : ℤ)) * ‖∫ η, (A ξ - A (ξ - η)) * a η * v (ξ - η) ∂μ‖ ≤
        C * (((fun η ↦ W[η] ^ (m + 1 + (u + (m : ℤ)).natAbs) * ‖a η‖) ⋆[
          ContinuousLinearMap.mul ℝ ℝ, μ] (fun ζ ↦ W[ζ] ^ u * ‖v ζ‖)) ξ) :=
  ⟨integrable_multiplier_sub_mul μ hA hDA u a v ξ ha hv hconv,
    weighted_norm_integral_multiplier_sub_le μ hA hDA u a v ξ hconv⟩

/-- For continuous inputs with compactly supported shift coefficient, the absolute
majorant is integrable at every frequency for any measure finite on compact sets. -/
theorem weighted_norm_integral_multiplier_sub_le_of_continuous
    [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [IsFiniteMeasureOnCompacts μ] (hA : Differentiable ℝ A)
    (hDA : ∀ z, ‖fderiv ℝ A z‖ ≤ C / W[z] ^ m)
    (u : ℤ) (a v : E → ℂ) (ξ : E) (ha : Continuous a) (hv : Continuous v)
    (haSupport : HasCompactSupport a) :
    Integrable (fun η ↦ (A ξ - A (ξ - η)) * a η * v (ξ - η)) μ ∧
      W[ξ] ^ (u + (m : ℤ)) * ‖∫ η, (A ξ - A (ξ - η)) * a η * v (ξ - η) ∂μ‖ ≤
        C * (((fun η ↦ W[η] ^ (m + 1 + (u + (m : ℤ)).natAbs) * ‖a η‖) ⋆[
          ContinuousLinearMap.mul ℝ ℝ, μ] (fun ζ ↦ W[ζ] ^ u * ‖v ζ‖)) ξ) := by
  have hw : Continuous (fun ζ : E ↦ W[ζ]) := continuous_const.add continuous_norm
  have hshift : Continuous (fun η : E ↦ ξ - η) := continuous_const.sub continuous_id
  have hin : Continuous (fun ζ ↦ W[ζ] ^ u * ‖v ζ‖) :=
    (hw.zpow₀ u fun ζ ↦ Or.inl (one_add_norm_pos ζ).ne').mul hv.norm
  have hout : Continuous (fun η ↦ W[η] ^ (m + 1 + (u + (m : ℤ)).natAbs) * ‖a η‖) :=
    (hw.pow _).mul ha.norm
  exact weighted_norm_integral_multiplier_sub_le_of_measurable μ hA hDA u a v ξ
    ha.measurable hv.measurable
    ((hout.mul (hin.comp hshift)).integrable_of_hasCompactSupport
      haSupport.norm.mul_left.mul_right)

end NLW
