module

public import NLW.Angular.HeatProfile
public import NLW.Angular.SmoothHeat

import NLW.Angular.LegendreMean
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Termwise integration of the zonal heat series -/

public section

open MeasureTheory
open scoped ContDiff

namespace NLW

private theorem norm_heat_mode_le (r t : ℝ) (x w : UnitSphere) (l : ℕ) :
    ‖(2 * (l : ℝ) + 1) * Real.exp (-(zonalEigen r l) * t) *
      legendre l (inner ℝ (x : Space) (w : Space))‖ ≤
      (2 * (l : ℝ) + 1) * Real.exp (-(zonalEigen r l) * t) := by
  have hx : ‖(x : Space)‖ = 1 := mem_sphere_zero_iff_norm.mp x.property
  have hw : ‖(w : Space)‖ = 1 := mem_sphere_zero_iff_norm.mp w.property
  have hinner := abs_real_inner_le_norm (x : Space) (w : Space)
  rw [hx, hw, one_mul] at hinner
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity :
    0 ≤ (2 * (l : ℝ) + 1) * Real.exp (-(zonalEigen r l) * t))]
  exact mul_le_of_le_one_right (by positivity) (abs_legendre_le_one l hinner)

private theorem summable_heat_weight {r t : ℝ} (hr : 0 < r) (ht : 0 < t) :
    Summable (fun l : ℕ => (2 * (l : ℝ) + 1) * Real.exp (-(zonalEigen r l) * t)) := by
  simpa only [pow_zero, mul_one] using summable_zonalHeat_weighted hr ht 0 0

/-- At positive time the heat series is absolutely summable at each pair of unit vectors,
including after multiplication by a scalar value of the input. -/
theorem summable_norm_heatProfile_mul_term {r t : ℝ} (hr : 0 < r) (ht : 0 < t)
    (x w : UnitSphere) (a : ℝ) :
    Summable (fun l : ℕ => ‖(2 * (l : ℝ) + 1) * Real.exp (-(zonalEigen r l) * t) *
      legendre l (inner ℝ (x : Space) (w : Space)) * a‖) := by
  apply ((summable_heat_weight hr ht).mul_right ‖a‖).of_nonneg_of_le
  · exact fun _ => norm_nonneg _
  · intro l
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (norm_heat_mode_le r t x w l) (norm_nonneg a)

private theorem integrable_heat_mode_mul (r t : ℝ) (x : UnitSphere) (l : ℕ)
    {f : Space → ℝ} (hf : Integrable (fun w : UnitSphere => f (w : Space)) sphereProb) :
    Integrable (fun w : UnitSphere =>
      (2 * (l : ℝ) + 1) * Real.exp (-(zonalEigen r l) * t) *
        legendre l (inner ℝ (x : Space) (w : Space)) * f (w : Space)) sphereProb := by
  have hproj : Continuous (fun w : UnitSphere => inner ℝ (x : Space) (w : Space)) :=
    (innerSL ℝ (x : Space)).continuous.comp continuous_subtypeVal
  have hmode : Continuous (fun w : UnitSphere =>
      (2 * (l : ℝ) + 1) * Real.exp (-(zonalEigen r l) * t) *
        legendre l (inner ℝ (x : Space) (w : Space))) :=
    ((contDiff_legendre l).continuous.comp hproj).const_mul _
  refine (hf.norm.const_mul ((2 * (l : ℝ) + 1) * Real.exp (-(zonalEigen r l) * t))).mono'
    (hmode.aestronglyMeasurable.mul hf.aestronglyMeasurable) ?_
  exact Filter.Eventually.of_forall fun w => by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (norm_heat_mode_le r t x w l) (norm_nonneg _)

/-- For integrable data on the sphere, the heat modes have summable integrals of their norms. -/
theorem summable_integral_norm_heatProfile_mul_term {r t : ℝ} (hr : 0 < r) (ht : 0 < t)
    {f : Space → ℝ} (hf : Integrable (fun w : UnitSphere => f (w : Space)) sphereProb)
    (x : UnitSphere) :
    Summable (fun l : ℕ => ∫ w : UnitSphere,
      ‖(2 * (l : ℝ) + 1) * Real.exp (-(zonalEigen r l) * t) *
        legendre l (inner ℝ (x : Space) (w : Space)) * f (w : Space)‖ ∂sphereProb) := by
  apply ((summable_heat_weight hr ht).mul_right
    (∫ w : UnitSphere, ‖f (w : Space)‖ ∂sphereProb)).of_nonneg_of_le
  · exact fun _ => integral_nonneg fun _ => norm_nonneg _
  · intro l
    rw [← integral_const_mul]
    apply integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
      (hf.norm.const_mul _)
    exact Filter.Eventually.of_forall fun w => by
      dsimp only
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (norm_heat_mode_le r t x w l) (norm_nonneg _)

/-- The defining spectral series of the heat evolution is absolutely summable at
positive time for integrable data on the sphere. -/
theorem summable_norm_smoothHeat_term {r t : ℝ} (hr : 0 < r) (ht : 0 < t)
    {f : Space → ℝ} (hf : Integrable (fun w : UnitSphere => f (w : Space)) sphereProb)
    (x : UnitSphere) :
    Summable (fun l : ℕ => ‖(2 * (l : ℝ) + 1) * Real.exp (-(zonalEigen r l) * t) *
      zonalIntegral (legendre l) f (x : Space)‖) := by
  apply (summable_integral_norm_heatProfile_mul_term hr ht hf x).of_nonneg_of_le
  · exact fun _ => norm_nonneg _
  · intro l
    unfold zonalIntegral
    rw [← integral_const_mul]
    simpa only [← mul_assoc] using
      (norm_integral_le_integral_norm (μ := sphereProb) (fun w : UnitSphere =>
        (2 * (l : ℝ) + 1) * Real.exp (-(zonalEigen r l) * t) *
          legendre l (inner ℝ (x : Space) (w : Space)) * f (w : Space)))

/-- The zonal heat series and kernel integral agree whenever the ambient data have
integrable restriction to the sphere. -/
theorem smoothHeat_eq_integral_heatProfile_of_integrable {r t : ℝ} (hr : 0 < r) (ht : 0 < t)
    {f : Space → ℝ} (hf : Integrable (fun w : UnitSphere => f (w : Space)) sphereProb)
    (x : UnitSphere) :
    smoothHeat r t f x =
      ∫ w : UnitSphere, heatProfile r t (inner ℝ (x : Space) (w : Space)) *
        f (w : Space) ∂sphereProb := by
  unfold smoothHeat zonalIntegral heatProfile
  simp_rw [← integral_const_mul, ← tsum_mul_right]
  simpa only [← mul_assoc] using
    integral_tsum_of_summable_integral_norm
      (fun l => integrable_heat_mode_mul r t x l hf)
      (summable_integral_norm_heatProfile_mul_term hr ht hf x)

/-- At positive time the spectral heat evolution of smooth data is given by
integration against the zonal heat profile. -/
theorem smoothHeat_eq_integral_heatProfile {r t : ℝ} (hr : 0 < r) (ht : 0 < t)
    {f : Space → ℝ} (hf : ContDiff ℝ ∞ f) (x : UnitSphere) :
    smoothHeat r t f x =
      ∫ w : UnitSphere, heatProfile r t (inner ℝ (x : Space) (w : Space)) *
        f (w : Space) ∂sphereProb := by
  let _ : CompactSpace UnitSphere :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space) 1)
  exact smoothHeat_eq_integral_heatProfile_of_integrable hr ht
    ((hf.continuous.comp continuous_subtypeVal).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) x

/-- The zonal heat kernel has mass one about every unit center at positive time. -/
theorem integral_heatProfile_eq_one {r t : ℝ} (hr : 0 < r) (ht : 0 < t) (x : UnitSphere) :
    (∫ w : UnitSphere, heatProfile r t (inner ℝ (x : Space) (w : Space)) ∂sphereProb) = 1 := by
  have h := smoothHeat_eq_integral_heatProfile_of_integrable hr ht
    (f := fun _ => 1) (integrable_const 1) x
  simp only [mul_one] at h
  rw [← h]
  unfold smoothHeat zonalIntegral
  have hx : ‖(x : Space)‖ = 1 := mem_sphere_zero_iff_norm.mp x.property
  simp_rw [mul_one, integral_legendre_zonal (x : Space) hx]
  rw [tsum_eq_single 0]
  · norm_num [zonalEigen]
  · intro l hl
    simp only [ite_eq_right hl, mul_zero]

end NLW
