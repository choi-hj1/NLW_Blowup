module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Scalar interpolation of gap forms

At a fixed vector, the form and its monodromy pullback are represented by their
scalar values. The derivative estimate and the seam identity can then be proved
using only those values and the corresponding squared norms.
-/

public section

open Filter
open scoped ContDiff Topology

namespace NLW

/-- The scalar interpolation between the endpoint forms, with affine corrections
of slope `δ` applied to the squared norms `X` and `Y`. -/
@[expose] noncomputable def gapInterpolation (χ : ℝ → ℝ) (s v X Y δ t : ℝ) : ℝ :=
  (1 - χ t) * (s + δ * t * X) + χ t * (v + δ * (t - Real.pi) * Y)

/-- The scalar interpolation is smooth whenever the cutoff is smooth. -/
theorem contDiff_gapInterpolation {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (s v X Y δ : ℝ) : ContDiff ℝ ∞ (gapInterpolation χ s v X Y δ) := by
  unfold gapInterpolation
  exact ((contDiff_const.sub hχ).mul
    (contDiff_const.add ((contDiff_const.mul contDiff_id).mul contDiff_const))).add
    (hχ.mul (contDiff_const.add
      ((contDiff_const.mul (contDiff_id.sub contDiff_const)).mul contDiff_const)))

/-- The derivative is the affine-slope average plus the cutoff derivative times
the difference between the corrected endpoint values. -/
theorem hasDerivAt_gapInterpolation {χ : ℝ → ℝ} {χ' t : ℝ}
    (hχ : HasDerivAt χ χ' t) (s v X Y δ : ℝ) :
    HasDerivAt (gapInterpolation χ s v X Y δ)
      (δ * ((1 - χ t) * X + χ t * Y) +
        χ' * (v - s + δ * (t - Real.pi) * Y - δ * t * X)) t := by
  have hleft : HasDerivAt (fun u : ℝ => s + δ * u * X) (δ * X) t := by
    simpa only [id_eq, mul_one] using
      (((hasDerivAt_id t).const_mul δ).mul_const X).const_add s
  have hright : HasDerivAt (fun u : ℝ => v + δ * (u - Real.pi) * Y) (δ * Y) t := by
    simpa only [id_eq, mul_one] using
      ((((hasDerivAt_id t).sub_const Real.pi).const_mul δ).mul_const Y).const_add v
  have h := (((hasDerivAt_const t (1 : ℝ)).sub hχ).mul hleft).add (hχ.mul hright)
  convert h using 1
  · funext u
    rfl
  · simp only [Pi.sub_apply]
    ring

/-- On the closed period, the scalar gap makes the cutoff term nonnegative
and the two corrected slopes each give at least `δ * X / 4`. -/
theorem gapInterpolation_deriv_lower_bound {χ : ℝ → ℝ} {s v X Y δ h t : ℝ}
    (hχ : DifferentiableAt ℝ χ t) (hmono : Monotone χ)
    (hχ₀ : 0 ≤ χ t) (hχ₁ : χ t ≤ 1)
    (ht₀ : 0 ≤ t) (htπ : t ≤ Real.pi)
    (hYlo : X / 4 ≤ Y) (hYhi : Y ≤ 4 * X) (hgap : h * X / 2 ≤ v - s)
    (hδ : 0 < δ) (hδeq : δ = h / 40) :
    δ * X / 4 ≤ deriv (gapInterpolation χ s v X Y δ) t := by
  have hX : 0 ≤ X := by linarith only [hYlo, hYhi]
  have hXlo : X / 4 ≤ X := by linarith only [hX]
  have hXhi : X ≤ 4 * X := by linarith only [hX]
  have hcost : t * X + (Real.pi - t) * Y ≤ 16 * X := calc
    t * X + (Real.pi - t) * Y ≤ t * (4 * X) + (Real.pi - t) * (4 * X) :=
      add_le_add (mul_le_mul_of_nonneg_left hXhi ht₀)
        (mul_le_mul_of_nonneg_left hYhi (sub_nonneg.mpr htπ))
    _ = Real.pi * (4 * X) := by ring
    _ ≤ 4 * (4 * X) :=
      mul_le_mul_of_nonneg_right Real.pi_le_four (mul_nonneg (by norm_num) hX)
    _ = 16 * X := by ring
  have hweighted := mul_le_mul_of_nonneg_left hcost hδ.le
  have hδX : 0 ≤ δ * X := mul_nonneg hδ.le hX
  have hscale : h = 40 * δ := by linarith only [hδeq]
  rw [hscale] at hgap
  have hdiff : 0 ≤ v - s + δ * (t - Real.pi) * Y - δ * t * X := by
    linarith only [hweighted, hgap, hδX]
  have havg : X / 4 ≤ (1 - χ t) * X + χ t * Y := calc
    X / 4 = (1 - χ t) * (X / 4) + χ t * (X / 4) := by ring
    _ ≤ (1 - χ t) * X + χ t * Y :=
      add_le_add (mul_le_mul_of_nonneg_left hXlo (sub_nonneg.mpr hχ₁))
        (mul_le_mul_of_nonneg_left hYlo hχ₀)
  rw [(hasDerivAt_gapInterpolation hχ.hasDerivAt s v X Y δ).deriv]
  calc
    δ * X / 4 = δ * (X / 4) := by ring
    _ ≤ δ * ((1 - χ t) * X + χ t * Y) := mul_le_mul_of_nonneg_left havg hδ.le
    _ ≤ _ := le_add_of_nonneg_right (mul_nonneg hmono.deriv_nonneg hdiff)

/-- When the two plateaus overlap after translation by one period, both sides of
the seam equal the same affine form. The additional values describe the form
and squared norm evaluated after applying the monodromy twice. -/
theorem gapInterpolation_seam {χ : ℝ → ℝ} {t : ℝ}
    (hzero : χ t = 0) (hone : χ (t + Real.pi) = 1)
    (s v w X Y Z δ : ℝ) :
    gapInterpolation χ s v X Y δ (t + Real.pi) = gapInterpolation χ v w Y Z δ t := by
  simp only [gapInterpolation, hzero, hone, sub_self, sub_zero, zero_mul,
    one_mul, zero_add, add_zero, add_sub_cancel_right]

/-- Plateaus near the two endpoints give equality of the shifted forms near zero. -/
theorem gapInterpolation_eventuallyEq_seam {χ : ℝ → ℝ}
    (hzero : ∀ᶠ t in 𝓝 (0 : ℝ), χ t = 0)
    (hone : ∀ᶠ t in 𝓝 (0 : ℝ), χ (t + Real.pi) = 1)
    (s v w X Y Z δ : ℝ) :
    (fun t => gapInterpolation χ s v X Y δ (t + Real.pi))
      =ᶠ[𝓝 0] gapInterpolation χ v w Y Z δ := by
  filter_upwards [hzero, hone] with t hz ho
  exact gapInterpolation_seam hz ho s v w X Y Z δ

/-- The smooth cutoff with transition between one quarter and three quarters
of the period. -/
noncomputable def gapInterpolationCutoff (t : ℝ) : ℝ :=
  Real.smoothTransition ((t - Real.pi / 4) / (Real.pi / 2))

/-- The gap interpolation cutoff is smooth on the real line. -/
theorem contDiff_gapInterpolationCutoff : ContDiff ℝ ∞ gapInterpolationCutoff := by
  unfold gapInterpolationCutoff
  exact Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)

/-- The gap interpolation cutoff is monotone. -/
theorem monotone_gapInterpolationCutoff : Monotone gapInterpolationCutoff := by
  intro a b hab
  apply Real.smoothTransition.monotone
  exact div_le_div_of_nonneg_right (sub_le_sub_right hab _) Real.pi_div_two_pos.le

/-- The gap interpolation cutoff takes values in the closed unit interval. -/
theorem gapInterpolationCutoff_mem_Icc (t : ℝ) :
    gapInterpolationCutoff t ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

/-- The cutoff vanishes on and to the left of the first quarter of the period. -/
theorem gapInterpolationCutoff_eq_zero {t : ℝ} (ht : t ≤ Real.pi / 4) :
    gapInterpolationCutoff t = 0 :=
  Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) Real.pi_div_two_pos.le)

/-- The cutoff equals one on and to the right of the third quarter of the period. -/
theorem gapInterpolationCutoff_eq_one {t : ℝ} (ht : 3 * Real.pi / 4 ≤ t) :
    gapInterpolationCutoff t = 1 := by
  apply Real.smoothTransition.one_of_one_le
  apply (le_div_iff₀ Real.pi_div_two_pos).2
  linarith only [ht]

/-- The constructed cutoff gives the scalar derivative bound throughout the period. -/
theorem gapInterpolationCutoff_deriv_lower_bound {s v X Y δ h t : ℝ}
    (ht₀ : 0 ≤ t) (htπ : t ≤ Real.pi)
    (hYlo : X / 4 ≤ Y) (hYhi : Y ≤ 4 * X) (hgap : h * X / 2 ≤ v - s)
    (hδ : 0 < δ) (hδeq : δ = h / 40) :
    δ * X / 4 ≤ deriv (gapInterpolation gapInterpolationCutoff s v X Y δ) t :=
  gapInterpolation_deriv_lower_bound
    ((contDiff_gapInterpolationCutoff.differentiable (by simp)) t)
    monotone_gapInterpolationCutoff (gapInterpolationCutoff_mem_Icc t).1
    (gapInterpolationCutoff_mem_Icc t).2 ht₀ htπ hYlo hYhi hgap hδ hδeq

/-- The concrete cutoff gives equality of the translated interpolations on an
open neighborhood of the seam. -/
theorem gapInterpolationCutoff_eventuallyEq_seam (s v w X Y Z δ : ℝ) :
    (fun t => gapInterpolation gapInterpolationCutoff s v X Y δ (t + Real.pi))
      =ᶠ[𝓝 0] gapInterpolation gapInterpolationCutoff v w Y Z δ := by
  refine gapInterpolation_eventuallyEq_seam ?_ ?_ s v w X Y Z δ
  · have hright : 0 < Real.pi / 4 := by linarith only [Real.pi_pos]
    filter_upwards [Iio_mem_nhds hright] with t ht
    exact gapInterpolationCutoff_eq_zero ht.le
  · have hleft : -(Real.pi / 4) < 0 := by linarith only [Real.pi_pos]
    filter_upwards [Ioi_mem_nhds hleft] with t ht
    have ht' : -(Real.pi / 4) < t := ht
    exact gapInterpolationCutoff_eq_one (by linarith only [ht'])

end NLW
