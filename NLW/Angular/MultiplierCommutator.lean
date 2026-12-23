module

public import NLW.Angular.CommutatorConvolution
public import NLW.Angular.FourierModulation

import Mathlib.Analysis.Fourier.Convolution
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Fourier spectrum of a spatial multiplier commutator -/

public section

open MeasureTheory
open scoped FourierTransform SchwartzMap Convolution

namespace NLW

local notation "s₂π" => (2 * Real.pi)
local notation "c₃" => (Real.sqrt ((s₂π ^ (3 : ℕ))⁻¹))
local notation "W[" x "]" => (1 + ‖x‖)


/-- The unitary angular-frequency Fourier transform of a Schwartz function on three-space. -/
noncomputable def unitaryAngularFourier (f : 𝓢(Space, ℂ)) : 𝓢(Space, ℂ) :=
  c₃ • SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    (LinearEquiv.smulOfNeZero ℝ Space s₂π⁻¹ (inv_ne_zero Real.two_pi_pos.ne')).toContinuousLinearEquiv
    (𝓕 f)

/-- The unitary angular transform is the angular transform times `(2π)⁻³ᐟ²`. -/
theorem unitaryAngularFourier_apply (f : 𝓢(Space, ℂ)) (ξ : Space) :
    unitaryAngularFourier f ξ = (c₃ : ℂ) * angularFourier f ξ := by
  rw [unitaryAngularFourier, smul_apply]
  simp only [SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply,
    LinearEquiv.coe_toContinuousLinearEquiv', LinearEquiv.smulOfNeZero_apply, angularFourier,
    ← SchwartzMap.fourier_coe, Complex.real_smul]

/-- The unitary angular transform uses the plane-wave kernel of frequency `-ξ`. -/
theorem unitaryAngularFourier_eq_integral (f : 𝓢(Space, ℂ)) (ξ : Space) :
    unitaryAngularFourier f ξ = (c₃ : ℂ) * ∫ x : Space, fourierPlaneWave (-ξ) x * f x := by
  rw [unitaryAngularFourier_apply, angularFourier_eq_integral]

/-- Plancherel's identity with ordinary angular-frequency volume. -/
theorem integral_norm_sq_unitaryAngularFourier (f : 𝓢(Space, ℂ)) :
    (∫ ξ : Space, ‖unitaryAngularFourier f ξ‖ ^ 2) = ∫ x : Space, ‖f x‖ ^ 2 := by
  have hscale := Measure.integral_comp_smul_of_nonneg volume
    (fun η : Space ↦ ‖𝓕 f η‖ ^ 2) s₂π⁻¹ (hR := inv_nonneg.mpr Real.two_pi_pos.le)
  simp only [finrank_euclideanSpace_fin, inv_pow, inv_inv, smul_eq_mul,
    SchwartzMap.integral_norm_sq_fourier] at hscale
  have hpoint (ξ : Space) :
      ‖unitaryAngularFourier f ξ‖ ^ 2 =
        (s₂π ^ (3 : ℕ))⁻¹ * ‖𝓕 f (s₂π⁻¹ • ξ)‖ ^ 2 := by
    rw [unitaryAngularFourier_apply, angularFourier, ← SchwartzMap.fourier_coe,
      norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt (by positivity)]
  simp_rw [hpoint]
  rw [integral_const_mul, hscale, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ Real.two_pi_pos.ne'),
    one_mul]

/-- Pointwise multiplication on complex-valued Schwartz functions. -/
noncomputable def schwartzMul (a v : 𝓢(Space, ℂ)) : 𝓢(Space, ℂ) :=
  SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) a v

/-- The product of two Schwartz functions evaluates to their pointwise product. -/
@[simp]
theorem schwartzMul_apply (a v : 𝓢(Space, ℂ)) (x : Space) :
    schwartzMul a v x = a x * v x := by
  rw [schwartzMul, SchwartzMap.pairing_apply_apply, ContinuousLinearMap.mul_apply']

/-- The Fourier transform of a pointwise product in Mathlib frequencies is the
convolution with respect to ordinary volume. -/
theorem fourier_schwartzMul_apply (a v : 𝓢(Space, ℂ)) (ξ : Space) :
    𝓕 (schwartzMul a v) ξ = ∫ η : Space, 𝓕 a η * 𝓕 v (ξ - η) := by
  let B := ContinuousLinearMap.mul ℂ ℂ
  have hinv : 𝓕⁻ (SchwartzMap.convolution B (𝓕 a) (𝓕 v)) = schwartzMul a v := by
    ext x
    simp only [SchwartzMap.fourierInv_apply_eq, SchwartzMap.compCLMOfContinuousLinearEquiv_apply,
      Function.comp_apply, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
      LinearIsometryEquiv.coe_neg, SchwartzMap.fourier_convolution,
      SchwartzMap.pairing_apply_apply, schwartzMul_apply]
    change (𝓕 (𝓕 a)) (-x) * (𝓕 (𝓕 v)) (-x) = _
    have h (f : 𝓢(Space, ℂ)) : (𝓕 (𝓕 f)) (-x) = f x := by
      have hi := congrArg (fun g : 𝓢(Space, ℂ) ↦ g x)
        (FourierTransform.fourierInv_fourier_eq (F := 𝓢(Space, ℂ)) f)
      simpa only [SchwartzMap.fourierInv_apply_eq, SchwartzMap.compCLMOfContinuousLinearEquiv_apply,
        Function.comp_apply, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
        LinearIsometryEquiv.coe_neg] using hi
    rw [h a, h v]
  rw [← hinv, FourierTransform.fourier_fourierInv_eq, SchwartzMap.convolution_apply]
  exact convolution_mul

/-- The unitary angular transform turns multiplication into convolution with factor
`(2π)⁻³ᐟ²`, where the convolution uses ordinary angular-frequency volume. -/
theorem unitaryAngularFourier_schwartzMul_apply (a v : 𝓢(Space, ℂ)) (ξ : Space) :
    unitaryAngularFourier (schwartzMul a v) ξ =
      (c₃ : ℂ) * ∫ η : Space, unitaryAngularFourier a η * unitaryAngularFourier v (ξ - η) := by
  let g : Space → ℂ := fun η ↦ angularFourier a η * angularFourier v (ξ - η)
  have hscale := Measure.integral_comp_smul_of_nonneg volume g s₂π (hR := Real.two_pi_pos.le)
  simp only [g, angularFourier, finrank_euclideanSpace_fin, smul_sub,
    smul_smul, inv_mul_cancel₀ Real.two_pi_pos.ne', one_smul, ← SchwartzMap.fourier_coe] at hscale
  have hc : (c₃ : ℂ) * (c₃ : ℂ) = (((s₂π ^ (3 : ℕ))⁻¹ : ℝ) : ℂ) := by
    exact_mod_cast (Real.mul_self_sqrt (show 0 ≤ (s₂π ^ (3 : ℕ))⁻¹ by positivity))
  rw [unitaryAngularFourier_apply, angularFourier, ← SchwartzMap.fourier_coe,
    fourier_schwartzMul_apply, hscale]
  simp only [unitaryAngularFourier_apply, Complex.real_smul]
  congr 1
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with η
  rw [← hc]
  simp only [angularFourier, smul_sub, ← SchwartzMap.fourier_coe]
  ring

/-- The commutator of the angular Fourier multiplier with multiplication by `a`,
with sign `A(D)(a v) - a A(D)v`. -/
noncomputable def multiplierCommutator (A : Space → ℂ) (a v : 𝓢(Space, ℂ)) : 𝓢(Space, ℂ) :=
  angularFourierMultiplier A (schwartzMul a v) - schwartzMul a (angularFourierMultiplier A v)

/-- The angular multiplier commutator evaluated at a spatial point. -/
theorem multiplierCommutator_apply (A : Space → ℂ) (a v : 𝓢(Space, ℂ)) (x : Space) :
    multiplierCommutator A a v x =
      angularFourierMultiplier A (schwartzMul a v) x - a x * angularFourierMultiplier A v x := by
  rw [multiplierCommutator, sub_apply, schwartzMul_apply]

private theorem unitaryAngularFourier_multiplier_apply {A : Space → ℂ}
    (hA : A.HasTemperateGrowth) (v : 𝓢(Space, ℂ)) (ξ : Space) :
    unitaryAngularFourier (angularFourierMultiplier A v) ξ = A ξ * unitaryAngularFourier v ξ := by
  rw [unitaryAngularFourier_apply, angularFourier_angularFourierMultiplier_apply hA,
    unitaryAngularFourier_apply]
  ring

private theorem integrable_schwartz_convolution_integrand (f g : 𝓢(Space, ℂ)) (ξ : Space) :
    Integrable (fun η : Space ↦ f η * g (ξ - η)) :=
  f.integrable.mul_bdd (g.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun η ↦ g.norm_le_seminorm ℝ (ξ - η))

/-- For a temperate symbol the commutator convolution is absolutely integrable
at every output frequency. -/
theorem integrable_unitaryAngularFourier_commutator_integrand {A : Space → ℂ}
    (hA : A.HasTemperateGrowth) (a v : 𝓢(Space, ℂ)) (ξ : Space) :
    Integrable (fun η : Space ↦ (A ξ - A (ξ - η)) *
      unitaryAngularFourier a η * unitaryAngularFourier v (ξ - η)) := by
  refine (((integrable_schwartz_convolution_integrand (unitaryAngularFourier a)
    (unitaryAngularFourier v) ξ).const_mul (A ξ)).sub
    (integrable_schwartz_convolution_integrand (unitaryAngularFourier a)
      (unitaryAngularFourier (angularFourierMultiplier A v)) ξ)).congr ?_
  filter_upwards [] with η
  simp only [Pi.sub_apply, unitaryAngularFourier_multiplier_apply hA]
  ring

/-- The commutator spectrum is the absolutely integrable symbol-difference convolution
in unitary angular frequency, with factor `(2π)⁻³ᐟ²`. -/
theorem unitaryAngularFourier_multiplierCommutator_apply {A : Space → ℂ}
    (hA : A.HasTemperateGrowth) (a v : 𝓢(Space, ℂ)) (ξ : Space) :
    unitaryAngularFourier (multiplierCommutator A a v) ξ =
      (c₃ : ℂ) * commutatorSpectrum A (unitaryAngularFourier a) (unitaryAngularFourier v) ξ := by
  have hsub (f g : 𝓢(Space, ℂ)) :
      unitaryAngularFourier (f - g) ξ = unitaryAngularFourier f ξ - unitaryAngularFourier g ξ := by
    simp only [unitaryAngularFourier, FourierTransform.fourier_sub, map_sub, smul_sub,
      sub_apply]
  rw [multiplierCommutator, hsub, unitaryAngularFourier_multiplier_apply hA,
    unitaryAngularFourier_schwartzMul_apply, unitaryAngularFourier_schwartzMul_apply,
    ← mul_left_comm (c₃ : ℂ), ← mul_sub, commutatorSpectrum]
  congr 1
  rw [← integral_const_mul, ← integral_sub
    ((integrable_schwartz_convolution_integrand (unitaryAngularFourier a)
      (unitaryAngularFourier v) ξ).const_mul (A ξ))
    (integrable_schwartz_convolution_integrand (unitaryAngularFourier a)
      (unitaryAngularFourier (angularFourierMultiplier A v)) ξ)]
  apply integral_congr_ae
  filter_upwards [] with η
  rw [unitaryAngularFourier_multiplier_apply hA]
  ring

/-- A symbol with derivative bounded by `C (1 + ‖ξ‖)⁻ᵐ` gains `m` weights on
the commutator. The coefficient costs `m + 3 + |u + m|` weights in squared `L²`.
All frequency integrals use unitary angular frequency. -/
theorem unitaryAngularFourier_multiplierCommutator_weighted_sq_le
    {A : Space → ℂ} {C : ℝ} {m : ℕ} (hA : A.HasTemperateGrowth)
    (hDA : ∀ z, ‖fderiv ℝ A z‖ ≤ C / W[z] ^ m) (u : ℤ) (a v : 𝓢(Space, ℂ)) :
    Integrable (fun ξ : Space ↦ (W[ξ] ^ (u + (m : ℤ)) *
      ‖unitaryAngularFourier (multiplierCommutator A a v) ξ‖) ^ 2) ∧
      (∫ ξ : Space, (W[ξ] ^ (u + (m : ℤ)) *
        ‖unitaryAngularFourier (multiplierCommutator A a v) ξ‖) ^ 2) ≤
        (s₂π ^ (3 : ℕ))⁻¹ * C ^ 2 * (∫ η : Space, (W[η] ^ (4 : ℕ))⁻¹) *
          (∫ η : Space, (W[η] ^ (m + 3 + (u + (m : ℤ)).natAbs) *
            ‖unitaryAngularFourier a η‖) ^ 2) *
          (∫ ζ : Space, (W[ζ] ^ u * ‖unitaryAngularFourier v ζ‖) ^ 2) := by
  let f := unitaryAngularFourier a
  let g := unitaryAngularFourier v
  let j := m + 1 + (u + (m : ℤ)).natAbs
  have hA' := hA.1.differentiable (by simp)
  obtain ⟨_, hint, hbound⟩ := commutator_spectrum_weighted_sq_le hA' hDA u f g
  have hpoint (ξ : Space) :
      (W[ξ] ^ (u + (m : ℤ)) * ‖unitaryAngularFourier (multiplierCommutator A a v) ξ‖) ^ 2 =
      (s₂π ^ (3 : ℕ))⁻¹ * (W[ξ] ^ (u + (m : ℤ)) * ‖commutatorSpectrum A f g ξ‖) ^ 2 := by
    rw [unitaryAngularFourier_multiplierCommutator_apply hA, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    change (W[ξ] ^ (u + (m : ℤ)) * (c₃ * ‖commutatorSpectrum A f g ξ‖)) ^ 2 = _
    rw [← mul_left_comm c₃, mul_pow, mul_pow, Real.sq_sqrt (by positivity), ← mul_pow]
  simp_rw [hpoint]
  refine ⟨hint.const_mul _, ?_⟩
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left hbound (by positivity)).trans ?_
  have hmoment := (weighted_l1_moment_le j f.continuous.aestronglyMeasurable
    (integrable_schwartz_weighted_sq f (j + 2))).2
  have hC : 0 ≤ C := by simpa using (norm_nonneg _).trans (hDA 0)
  have hs := pow_le_pow_left₀
    (show 0 ≤ C * ∫ η : Space, W[η] ^ j * ‖f η‖ from
      mul_nonneg hC (integral_nonneg fun η ↦ by positivity))
    (mul_le_mul_of_nonneg_left hmoment hC) 2
  rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (integral_nonneg fun η : Space ↦ by positivity),
    Real.sq_sqrt (integral_nonneg fun η : Space ↦ sq_nonneg (W[η] ^ (j + 2) * ‖f η‖))] at hs
  have he : j + 2 = m + 3 + (u + (m : ℤ)).natAbs := by omega
  rw [he] at hs
  simpa only [mul_assoc, mul_pow] using
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hs
      (integral_nonneg (μ := volume) fun ζ : Space ↦ sq_nonneg (W[ζ] ^ u * ‖g ζ‖)))
      (show 0 ≤ (s₂π ^ (3 : ℕ))⁻¹ by positivity))

end NLW
