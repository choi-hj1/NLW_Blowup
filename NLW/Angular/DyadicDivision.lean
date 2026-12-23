module

public import NLW.Angular.DyadicCutoff
public import NLW.Angular.DyadicCoefficient

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.NormNum

/-! # Division of the annular cutoff by the tenth radial power -/

public section

namespace NLW

open Filter MeasureTheory FourierTransform
open scoped ContDiff SchwartzMap FourierTransform Topology

/-- The real annular cutoff divided by the tenth radial power, with value zero at the origin. -/
noncomputable def dyadicDivision (ξ : Space) : ℝ :=
  dyadicCutoff ξ / ‖ξ‖ ^ (10 : ℕ)

/-- Pointwise formula for the real divided cutoff. -/
theorem dyadicDivision_apply (ξ : Space) :
    dyadicDivision ξ = dyadicCutoff ξ / ‖ξ‖ ^ (10 : ℕ) := by
  unfold dyadicDivision
  rfl

/-- The divided cutoff vanishes wherever the original cutoff vanishes. -/
theorem dyadicDivision_eq_zero {ξ : Space} (hξ : dyadicCutoff ξ = 0) :
    dyadicDivision ξ = 0 := by
  rw [dyadicDivision, hξ, zero_div]

/-- The divided cutoff takes value zero at the origin. -/
@[simp] theorem dyadicDivision_zero : dyadicDivision 0 = 0 := by
  rw [dyadicDivision, norm_zero, zero_pow (by decide : (10 : ℕ) ≠ 0), div_zero]

/-- The divided cutoff is smooth, since it is identically zero near the origin. -/
theorem contDiff_dyadicDivision : ContDiff ℝ ∞ dyadicDivision := by
  rw [contDiff_iff_contDiffAt]
  intro ξ
  by_cases hξ : ξ = 0
  · subst ξ
    apply (contDiff_const (c := (0 : ℝ))).contDiffAt.congr_of_eventuallyEq
    filter_upwards [Metric.ball_mem_nhds (0 : Space) (by norm_num : (0 : ℝ) < 1 / 8)]
      with x hx
    have hnorm : ‖x‖ < (1 : ℝ) / 8 := by
      simpa only [Metric.mem_ball, dist_zero_right] using hx
    exact dyadicDivision_eq_zero (dyadicCutoff_eq_zero (Or.inl hnorm.le))
  · have hnorm : ContDiffAt ℝ ∞ (fun x : Space ↦ ‖x‖) ξ :=
      contDiffAt_norm ℝ hξ
    exact contDiff_dyadicCutoff.contDiffAt.div (hnorm.pow 10)
      (pow_ne_zero 10 (norm_ne_zero_iff.mpr hξ))

/-- The divided cutoff is supported in the topological support of the original cutoff. -/
theorem tsupport_dyadicDivision_subset : tsupport dyadicDivision ⊆ tsupport dyadicCutoff := by
  apply closure_mono
  intro ξ hξ
  exact fun h => hξ (dyadicDivision_eq_zero h)

/-- The divided cutoff has compact support. -/
theorem hasCompactSupport_dyadicDivision : HasCompactSupport dyadicDivision :=
  hasCompactSupport_dyadicCutoff.of_isClosed_subset isClosed_closure
    tsupport_dyadicDivision_subset

/-- Multiplying the divided cutoff by the tenth radial power recovers the real cutoff. -/
theorem dyadicCutoff_eq_norm_pow_mul_dyadicDivision (ξ : Space) :
    dyadicCutoff ξ = ‖ξ‖ ^ (10 : ℕ) * dyadicDivision ξ := by
  by_cases hξ : ξ = 0
  · subst ξ
    rw [dyadicCutoff_eq_zero (Or.inl (by norm_num)), dyadicDivision_zero, mul_zero]
  · rw [dyadicDivision, mul_div_cancel₀ _ (pow_ne_zero 10 (norm_ne_zero_iff.mpr hξ))]

/-- The original annular cutoff as a complex Schwartz multiplier symbol. -/
noncomputable def dyadicCutoffComplexSchwartz : 𝓢(Space, ℂ) :=
  dyadicCutoffSchwartz.postcompCLM Complex.ofRealCLM

/-- The divided annular cutoff as a complex Schwartz multiplier symbol. -/
noncomputable def dyadicDivisionSchwartz : 𝓢(Space, ℂ) :=
  (hasCompactSupport_dyadicDivision.toSchwartzMap contDiff_dyadicDivision).postcompCLM
    Complex.ofRealCLM

/-- The complex Schwartz cutoff evaluates to the real cutoff embedded in the complex numbers. -/
@[simp] theorem dyadicCutoffComplexSchwartz_apply (ξ : Space) :
    dyadicCutoffComplexSchwartz ξ = (dyadicCutoff ξ : ℂ) := by
  rw [dyadicCutoffComplexSchwartz, SchwartzMap.postcompCLM_apply, Complex.ofRealCLM_apply,
    dyadicCutoffSchwartz_apply]

/-- The complex Schwartz symbol evaluates to the real quotient embedded in the complex numbers. -/
@[simp] theorem dyadicDivisionSchwartz_apply (ξ : Space) :
    dyadicDivisionSchwartz ξ = (dyadicDivision ξ : ℂ) := by
  rw [dyadicDivisionSchwartz, SchwartzMap.postcompCLM_apply, Complex.ofRealCLM_apply]
  rfl

/-- The complex divided symbol has support in the same closed annulus as the real cutoff. -/
theorem tsupport_dyadicDivisionSchwartz_subset :
    tsupport (dyadicDivisionSchwartz : Space → ℂ) ⊆
      {ξ : Space | (1 : ℝ) / 8 ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ 4} := by
  have h : tsupport (dyadicDivisionSchwartz : Space → ℂ) ⊆ tsupport dyadicDivision := by
    apply closure_mono
    intro ξ hξ
    exact fun hz => hξ (by rw [dyadicDivisionSchwartz_apply, hz, Complex.ofReal_zero])
  exact h.trans (tsupport_dyadicDivision_subset.trans tsupport_dyadicCutoff_subset)

/-- The divided Schwartz symbol has compact support. -/
theorem hasCompactSupport_dyadicDivisionSchwartz :
    HasCompactSupport (dyadicDivisionSchwartz : Space → ℂ) := by
  apply (isCompact_closedBall (0 : Space) 4).of_isClosed_subset isClosed_closure
  intro ξ hξ
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (tsupport_dyadicDivisionSchwartz_subset hξ).2

/-- The complex symbols satisfy the pointwise factorization used to transfer ten derivatives. -/
theorem dyadicCutoffComplexSchwartz_factor (ξ : Space) :
    dyadicCutoffComplexSchwartz ξ = (‖ξ‖ ^ (10 : ℕ)) • dyadicDivisionSchwartz ξ := by
  rw [dyadicCutoffComplexSchwartz_apply, dyadicDivisionSchwartz_apply,
    ← Complex.ofRealCLM_apply, ← Complex.ofRealCLM_apply, ← map_smul, smul_eq_mul,
    dyadicCutoff_eq_norm_pow_mul_dyadicDivision]

/-- At positive scale the radial factor separates into a frequency power and a scale power. -/
theorem dyadicCutoffComplexSchwartz_scaled_factor {r : ℝ} (hr : 0 < r) (ξ : Space) :
    dyadicCutoffComplexSchwartz (r⁻¹ • ξ) =
      (r ^ (10 : ℕ))⁻¹ • (‖ξ‖ ^ (10 : ℕ)) • dyadicDivisionSchwartz (r⁻¹ • ξ) := by
  rw [dyadicCutoffComplexSchwartz_factor, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr hr.le), mul_pow, inv_pow, smul_smul]

/-- The inverse Fourier transform of the divided symbol is integrable. -/
theorem integrable_fourierInv_dyadicDivisionSchwartz :
    Integrable (fun x : Space ↦ 𝓕⁻ dyadicDivisionSchwartz x) :=
  (𝓕⁻ dyadicDivisionSchwartz : 𝓢(Space, ℂ)).integrable

/-- The fixed integral of the norm of the inverse Fourier transform of the divided symbol. -/
noncomputable def dyadicDivisionKernelMass : ℝ :=
  ∫ x : Space, ‖𝓕⁻ dyadicDivisionSchwartz x‖

/-- The fixed kernel mass is nonnegative. -/
theorem dyadicDivisionKernelMass_nonneg : 0 ≤ dyadicDivisionKernelMass := by
  rw [dyadicDivisionKernelMass]
  exact integral_nonneg fun _ => norm_nonneg _

/-- Dilation in frequency gives the inverse Fourier kernel with the cubic Jacobian. -/
theorem fourierInv_scaled_dyadicDivisionSchwartz {r : ℝ} (hr : 0 < r) (x : Space) :
    𝓕⁻ (fun ξ : Space ↦ dyadicDivisionSchwartz (r⁻¹ • ξ)) x =
      r ^ 3 • 𝓕⁻ dyadicDivisionSchwartz (r • x) :=
  fourierInv_dilated_symbol hr dyadicDivisionSchwartz x

/-- The kernel at every positive scale is integrable. -/
theorem integrable_scaled_dyadicDivisionKernel {r : ℝ} (hr : 0 < r) :
    Integrable (fun x : Space ↦ r ^ 3 • 𝓕⁻ dyadicDivisionSchwartz (r • x)) :=
  (integrable_fourierInv_dyadicDivisionSchwartz.comp_smul hr.ne').smul (r ^ 3)

/-- The integral of the norm of the rescaled kernel is independent of the positive scale. -/
theorem integral_norm_scaled_dyadicDivisionKernel {r : ℝ} (hr : 0 < r) :
    (∫ x : Space, ‖r ^ 3 • 𝓕⁻ dyadicDivisionSchwartz (r • x)‖) =
      dyadicDivisionKernelMass := by
  rw [dyadicDivisionKernelMass]
  exact integral_norm_scaled_kernel hr _

/-- At every positive scale the cutoff multiplier transfers five negative Laplacians,
with the exact Fourier normalization. -/
theorem scaled_dyadicCutoff_eq_negLaplacian_five {r : ℝ} (hr : 0 < r)
    (a : 𝓢(Space, ℂ)) :
    scaledSchwartzMultiplier r dyadicCutoffComplexSchwartz a =
      ((2 * Real.pi * r) ^ (10 : ℕ))⁻¹ •
        scaledSchwartzMultiplier r dyadicDivisionSchwartz ((schwartzNegLaplacian^[5]) a) :=
  scaledSchwartzMultiplier_eq_negLaplacian_five hr dyadicCutoffComplexSchwartz
    dyadicDivisionSchwartz a dyadicCutoffComplexSchwartz_factor

/-- The fixed cutoff gives a dyadic supremum-norm estimate with the same kernel mass at every
dyadic index. -/
theorem sup_norm_dyadicCutoff_coefficient_le (m : ℕ) (a : 𝓢(Space, ℂ)) :
    ‖(scaledSchwartzMultiplier ((2 : ℝ) ^ m) dyadicCutoffComplexSchwartz
      a).toBoundedContinuousFunction‖ ≤
      (((2 * Real.pi) ^ (10 : ℕ))⁻¹ * dyadicDivisionKernelMass) *
        (((2 : ℝ) ^ m) ^ (10 : ℕ))⁻¹ *
          ‖((schwartzNegLaplacian^[5]) a).toBoundedContinuousFunction‖ := by
  rw [dyadicDivisionKernelMass]
  exact sup_norm_dyadic_coefficient_le m dyadicCutoffComplexSchwartz dyadicDivisionSchwartz
    a dyadicCutoffComplexSchwartz_factor

end NLW

end
