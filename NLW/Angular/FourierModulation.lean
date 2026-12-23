module

public import NLW.Statement
public import Mathlib.Analysis.Distribution.FourierMultiplier

import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Modulation and Fourier multipliers in angular frequency -/

public section

open MeasureTheory
open scoped FourierTransform SchwartzMap

namespace NLW

/-- The plane wave of angular frequency `w`. -/
@[expose] noncomputable def fourierPlaneWave (w x : Space) : ℂ :=
  Complex.exp (Complex.I * (inner ℝ w x : ℝ))

/-- Plane waves have temperate growth, including all their derivatives. -/
theorem hasTemperateGrowth_fourierPlaneWave (w : Space) :
    (fourierPlaneWave w).HasTemperateGrowth := by
  have h : fourierPlaneWave w =
      (fun t : ℝ => Complex.exp (t * Complex.I)) ∘ innerSL ℝ w := by
    funext x
    simp only [fourierPlaneWave, Function.comp_apply, innerSL_apply_apply, mul_comm Complex.I]
  rw [h]
  exact Complex.hasTemperateGrowth_exp_mul_I.comp (innerSL ℝ w).hasTemperateGrowth

/-- Multiply a complex Schwartz function by a plane wave. -/
@[expose] noncomputable def fourierModulation (w : Space) : 𝓢(Space, ℂ) →L[ℂ] 𝓢(Space, ℂ) :=
  SchwartzMap.smulLeftCLM ℂ (fourierPlaneWave w)

/-- Schwartz modulation evaluates to multiplication by the plane wave. -/
theorem fourierModulation_apply (w : Space) (f : 𝓢(Space, ℂ)) (x : Space) :
    fourierModulation w f x = fourierPlaneWave w x * f x :=
  SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_fourierPlaneWave w) f x

private theorem two_pi_pos : 0 < 2 * Real.pi :=
  mul_pos zero_lt_two Real.pi_pos

/-- In Mathlib frequency, multiplication by the plane wave translates by `w / (2π)`. -/
theorem fourier_fourierModulation_apply (w : Space) (f : 𝓢(Space, ℂ)) (ξ : Space) :
    (𝓕 (fourierModulation w f)) ξ = (𝓕 f) (ξ - (2 * Real.pi)⁻¹ • w) := by
  simp only [SchwartzMap.fourier_coe, Real.fourier_eq', smul_eq_mul]
  apply integral_congr_ae
  filter_upwards [] with x
  rw [fourierModulation_apply, fourierPlaneWave, ← mul_assoc, ← Complex.exp_add]
  congr 2
  rw [real_inner_comm x w, inner_sub_right, real_inner_smul_right]
  push_cast
  field_simp [two_pi_pos.ne', Real.pi_ne_zero]
  ring

/-- The angular-frequency Fourier transform is Mathlib's transform at `ξ / (2π)`. -/
@[expose] noncomputable def angularFourier (f : Space → ℂ) (ξ : Space) : ℂ :=
  𝓕 f ((2 * Real.pi)⁻¹ • ξ)

/-- The inverse angular-frequency transform uses the volume factor `(2π)⁻³`. -/
@[expose] noncomputable def angularFourierInv (g : Space → ℂ) (x : Space) : ℂ :=
  ((2 * Real.pi) ^ 3)⁻¹ • ∫ ξ : Space, fourierPlaneWave ξ x * g ξ

/-- The forward angular-frequency transform has the kernel `exp(-i ⟪ξ,x⟫)`. -/
theorem angularFourier_eq_integral (f : Space → ℂ) (ξ : Space) :
    angularFourier f ξ = ∫ x : Space, fourierPlaneWave (-ξ) x * f x := by
  rw [angularFourier, Real.fourier_eq']
  apply integral_congr_ae
  filter_upwards [] with x
  rw [smul_eq_mul, fourierPlaneWave]
  congr 2
  rw [inner_neg_left, real_inner_comm x ξ, real_inner_smul_right]
  push_cast
  field_simp [two_pi_pos.ne', Real.pi_ne_zero]

/-- Changing variables from Mathlib frequency to angular frequency in the inverse integral. -/
theorem angularFourierInv_eq_fourierInv (g : Space → ℂ) (x : Space) :
    angularFourierInv g x = 𝓕⁻ (fun ξ : Space => g ((2 * Real.pi) • ξ)) x := by
  rw [Real.fourierInv_eq']
  calc
    _ = ∫ ξ : Space, fourierPlaneWave ((2 * Real.pi) • ξ) x * g ((2 * Real.pi) • ξ) := by
      simpa only [angularFourierInv, finrank_euclideanSpace_fin] using
        (Measure.integral_comp_smul_of_nonneg volume
          (fun ξ : Space => fourierPlaneWave ξ x * g ξ) _ (hR := two_pi_pos.le)).symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [] with ξ
      rw [fourierPlaneWave, real_inner_smul_left, smul_eq_mul]
      push_cast
      ring_nf

/-- Angular-frequency inversion holds pointwise on Schwartz functions. -/
theorem angularFourierInv_angularFourier (f : 𝓢(Space, ℂ)) (x : Space) :
    angularFourierInv (angularFourier f) x = f x := by
  rw [angularFourierInv_eq_fourierInv]
  simp only [angularFourier, smul_smul, inv_mul_cancel₀ two_pi_pos.ne', one_smul]
  rw [← SchwartzMap.fourier_coe, ← SchwartzMap.fourierInv_coe, FourierTransform.fourierInv_fourier_eq]

/-- In angular frequency, modulation shifts the Fourier transform by exactly `w`. -/
theorem angularFourier_fourierModulation_apply (w : Space) (f : 𝓢(Space, ℂ)) (ξ : Space) :
    angularFourier (fourierModulation w f) ξ = angularFourier f (ξ - w) := by
  simp only [angularFourier, ← SchwartzMap.fourier_coe, fourier_fourierModulation_apply, smul_sub]

/-- The Fourier multiplier with symbol specified in angular frequency. -/
@[expose] noncomputable def angularFourierMultiplier (m : Space → ℂ) :
    𝓢(Space, ℂ) →L[ℂ] 𝓢(Space, ℂ) :=
  SchwartzMap.fourierMultiplierCLM ℂ (fun ξ : Space => m ((2 * Real.pi) • ξ))

private theorem scaledSymbol_hasTemperateGrowth {m : Space → ℂ} (hm : m.HasTemperateGrowth) :
    (fun ξ : Space => m ((2 * Real.pi) • ξ)).HasTemperateGrowth :=
  hm.comp (((2 * Real.pi) • ContinuousLinearMap.id ℝ Space).hasTemperateGrowth)

/-- Applying an angular Fourier multiplier multiplies the angular spectrum by its symbol. -/
theorem angularFourier_angularFourierMultiplier_apply {m : Space → ℂ} (hm : m.HasTemperateGrowth)
    (f : 𝓢(Space, ℂ)) (ξ : Space) :
    angularFourier (angularFourierMultiplier m f) ξ = m ξ * angularFourier f ξ := by
  simp only [angularFourierMultiplier, angularFourier, ← SchwartzMap.fourier_coe,
    SchwartzMap.fourierMultiplierCLM_apply, FourierTransform.fourier_fourierInv_eq,
    SchwartzMap.smulLeftCLM_apply_apply (scaledSymbol_hasTemperateGrowth hm), smul_eq_mul,
    smul_smul, mul_inv_cancel₀ two_pi_pos.ne', one_smul]

/-- The inverse integral for an angular Fourier multiplier is absolutely integrable. -/
theorem integrable_angularFourierMultiplier_kernel {m : Space → ℂ} (hm : m.HasTemperateGrowth)
    (f : 𝓢(Space, ℂ)) (x : Space) :
    Integrable (fun ξ : Space => fourierPlaneWave ξ x * (m ξ * angularFourier f ξ)) := by
  have h := ((𝓕 (angularFourierMultiplier m f)) : 𝓢(Space, ℂ)).integrable (μ := volume)
  have hs := h.comp_smul (inv_ne_zero two_pi_pos.ne')
  change Integrable (angularFourier (angularFourierMultiplier m f)) at hs
  rw [funext (angularFourier_angularFourierMultiplier_apply hm f)] at hs
  refine hs.bdd_mul (c := 1) (f := fun ξ : Space => fourierPlaneWave ξ x) ?_ ?_
  · have hsym : (fun ξ : Space => fourierPlaneWave ξ x) = fourierPlaneWave x := by
      funext ξ
      rw [fourierPlaneWave, fourierPlaneWave, real_inner_comm x ξ]
    rw [hsym]
    exact (hasTemperateGrowth_fourierPlaneWave x).1.continuous.aestronglyMeasurable
  · filter_upwards [] with ξ
    simp only [fourierPlaneWave, Complex.norm_exp_I_mul_ofReal, le_rfl]

/-- Two angular Fourier multipliers on either side of a modulation use the output
frequency for the left symbol and the input frequency for the right symbol. -/
theorem angularFourier_multiplier_modulation_multiplier_apply {a b : Space → ℂ}
    (ha : a.HasTemperateGrowth) (hb : b.HasTemperateGrowth)
    (w : Space) (f : 𝓢(Space, ℂ)) (ξ : Space) :
    angularFourier (angularFourierMultiplier a
      (fourierModulation w (angularFourierMultiplier b f))) ξ =
      a ξ * (b (ξ - w) * angularFourier f (ξ - w)) := by
  rw [angularFourier_angularFourierMultiplier_apply ha, angularFourier_fourierModulation_apply,
    angularFourier_angularFourierMultiplier_apply hb]

/-- The modulated multiplier product is recovered by the angular-frequency inverse integral. -/
theorem multiplier_modulation_multiplier_apply_eq_integral {a b : Space → ℂ}
    (ha : a.HasTemperateGrowth) (hb : b.HasTemperateGrowth)
    (w : Space) (f : 𝓢(Space, ℂ)) (x : Space) :
    angularFourierMultiplier a (fourierModulation w (angularFourierMultiplier b f)) x =
      ((2 * Real.pi) ^ 3)⁻¹ • ∫ ξ : Space, fourierPlaneWave ξ x *
        (a ξ * (b (ξ - w) * angularFourier f (ξ - w))) := by
  rw [← angularFourierInv_angularFourier
    (angularFourierMultiplier a (fourierModulation w (angularFourierMultiplier b f))) x]
  simp only [angularFourierInv, angularFourier_multiplier_modulation_multiplier_apply ha hb]

/-- The inverse kernel for the two-sided multiplier formula is absolutely integrable. -/
theorem integrable_multiplier_modulation_multiplier_kernel {a b : Space → ℂ}
    (ha : a.HasTemperateGrowth) (hb : b.HasTemperateGrowth)
    (w : Space) (f : 𝓢(Space, ℂ)) (x : Space) :
    Integrable (fun ξ : Space => fourierPlaneWave ξ x *
      (a ξ * (b (ξ - w) * angularFourier f (ξ - w)))) := by
  simpa only [angularFourier_angularFourierMultiplier_apply hb,
    angularFourier_fourierModulation_apply] using
    integrable_angularFourierMultiplier_kernel ha (fourierModulation w (angularFourierMultiplier b f)) x

/-- In the input frequency variable, the left symbol is evaluated at `η + w`
and the plane wave of frequency `w` factors out of the inverse integral. -/
theorem multiplier_modulation_multiplier_apply_eq_shifted_integral {a b : Space → ℂ}
    (ha : a.HasTemperateGrowth) (hb : b.HasTemperateGrowth)
    (w : Space) (f : 𝓢(Space, ℂ)) (x : Space) :
    angularFourierMultiplier a (fourierModulation w (angularFourierMultiplier b f)) x =
      fourierPlaneWave w x * (((2 * Real.pi) ^ 3)⁻¹ • ∫ η : Space,
        fourierPlaneWave η x * (a (η + w) * (b η * angularFourier f η))) := by
  rw [multiplier_modulation_multiplier_apply_eq_integral ha hb]
  let kernel := fun ξ : Space => fourierPlaneWave ξ x *
    (a ξ * (b (ξ - w) * angularFourier f (ξ - w)))
  change ((2 * Real.pi) ^ 3)⁻¹ • (∫ ξ, kernel ξ) = _
  rw [← integral_add_right_eq_self kernel w]
  have h (η : Space) : kernel (η + w) = fourierPlaneWave w x *
      (fourierPlaneWave η x * (a (η + w) * (b η * angularFourier f η))) := by
    have hphase : fourierPlaneWave (η + w) x = fourierPlaneWave w x * fourierPlaneWave η x := by
      rw [fourierPlaneWave, fourierPlaneWave, fourierPlaneWave, inner_add_left,
        Complex.ofReal_add, mul_add, Complex.exp_add, mul_comm]
    simp only [kernel, add_sub_cancel_right, hphase, mul_assoc]
  simp only [h, integral_const_mul, mul_smul_comm]

/-- A closed ball of radius `r` translated by `w` is disjoint from the closed ball
of radius `2r` at the origin when `3r < ‖w‖`. -/
theorem disjoint_closedBall_translate_two_mul {w : Space} {r : ℝ} (hw : 3 * r < ‖w‖) :
    Disjoint (Metric.closedBall w r) (Metric.closedBall (0 : Space) (2 * r)) := by
  refine Set.disjoint_left.mpr fun ξ hnear hsmall => ?_
  rw [Metric.mem_closedBall, dist_eq_norm] at hnear
  rw [Metric.mem_closedBall, dist_zero_right] at hsmall
  have htriangle : ‖w‖ ≤ ‖w - ξ‖ + ‖ξ‖ := by
    simpa only [add_comm] using norm_le_insert' w ξ
  rw [norm_sub_rev] at htriangle
  linarith only [hw, hnear, hsmall, htriangle]

/-- Modulation moves a spectrum supported in the radius-`r` ball into the ball centered at `w`. -/
theorem support_angularFourier_fourierModulation_subset_closedBall (w : Space)
    (f : 𝓢(Space, ℂ)) {r : ℝ}
    (hf : Function.support (angularFourier f) ⊆ Metric.closedBall (0 : Space) r) :
    Function.support (angularFourier (fourierModulation w f)) ⊆ Metric.closedBall w r := by
  intro ξ hξ
  rw [Function.mem_support, angularFourier_fourierModulation_apply] at hξ
  have h := hf (Function.mem_support.mpr hξ)
  simpa only [Metric.mem_closedBall, dist_eq_norm, sub_zero] using h

/-- After the shift, every frequency in the closed ball of twice the original radius vanishes. -/
theorem angularFourier_fourierModulation_eq_zero_of_mem_closedBall (w : Space)
    (f : 𝓢(Space, ℂ)) {r : ℝ}
    (hf : Function.support (angularFourier f) ⊆ Metric.closedBall (0 : Space) r)
    (hw : 3 * r < ‖w‖) {ξ : Space} (hξ : ξ ∈ Metric.closedBall (0 : Space) (2 * r)) :
    angularFourier (fourierModulation w f) ξ = 0 := by
  by_contra h
  have hnear := support_angularFourier_fourierModulation_subset_closedBall w f hf
    (Function.mem_support.mpr h)
  exact Set.disjoint_left.mp (disjoint_closedBall_translate_two_mul hw) hnear hξ

/-- A multiplier supported in the radius-`2r` ball kills the modulation of
any input localized by a multiplier supported in the radius-`r` ball. -/
theorem multiplier_modulation_multiplier_eq_zero_of_support {a b : Space → ℂ}
    (ha : a.HasTemperateGrowth) (hb : b.HasTemperateGrowth)
    {w : Space} {r : ℝ} (hw : 3 * r < ‖w‖)
    (hasupp : Function.support a ⊆ Metric.closedBall (0 : Space) (2 * r))
    (hbsupp : Function.support b ⊆ Metric.closedBall (0 : Space) r)
    (f : 𝓢(Space, ℂ)) :
    angularFourierMultiplier a (fourierModulation w (angularFourierMultiplier b f)) = 0 := by
  have hinput : Function.support (angularFourier (angularFourierMultiplier b f)) ⊆
      Metric.closedBall (0 : Space) r := by
    intro ξ hξ
    apply hbsupp
    rw [Function.mem_support, angularFourier_angularFourierMultiplier_apply hb] at hξ
    exact Function.mem_support.mpr fun hzero => hξ (by rw [hzero, zero_mul])
  have hzero (ξ : Space) :
      angularFourier (angularFourierMultiplier a
        (fourierModulation w (angularFourierMultiplier b f))) ξ = 0 := by
    rw [angularFourier_angularFourierMultiplier_apply ha]
    by_cases hξ : ξ ∈ Metric.closedBall (0 : Space) (2 * r)
    · rw [angularFourier_fourierModulation_eq_zero_of_mem_closedBall w _ hinput hw hξ, mul_zero]
    · have hz : a ξ = 0 := by
        by_contra hn
        exact hξ (hasupp (Function.mem_support.mpr hn))
      rw [hz, zero_mul]
  ext x
  rw [← angularFourierInv_angularFourier
    (angularFourierMultiplier a (fourierModulation w (angularFourierMultiplier b f))) x]
  simp only [angularFourierInv, hzero, mul_zero, integral_zero, smul_zero, zero_apply]

end NLW
