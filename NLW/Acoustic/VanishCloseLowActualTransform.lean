module

public import NLW.Acoustic.VanishCloseLowActualDecay
public import NLW.Scalar.LowCarrierPhysicalEvolution
public import NLW.Acoustic.VanishCloseRowsEvolution

import all NLW.Scalar.AdjointEnergy
import all NLW.Scalar.AdjointLowPair
import all NLW.Scalar.AdjointLowRealization
import all NLW.Scalar.LowSignedTimeDomain
import NLW.Scalar.MeanTail
import all NLW.Scalar.AdjointLowSpacetime
import NLW.Acoustic.VanishCloseFixedRowsSlices
import NLW.Acoustic.VanishCloseRowsSlices
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The spatial Fourier transform of a physical field

Lemma 8.7. The unitary transform of a smooth compactly supported field in the radian frequency has
decay, does not increase the `L²` norm, and turns derivatives in the position into multiplications
and the derivative in the time into the derivative of the slices.

* `physicalCarrierAngularProfile_decay`: decay in the frequency.
* `physicalCarrierAngularProfile_le`: the bound of the `L²` norm.
* `physicalCarrierAngularProfile_deriv`, `hasDerivAt_physicalCarrierAngularProfile`: derivatives.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff FourierTransform Topology

namespace NLW

local notation "CT" => ScalarCoordinates 3
local notation "FT" => ℝ × Space
local notation "MFT" => (Measure.prod (volume : Measure ℝ) (volume : Measure Space))
local notation "J" => japaneseBracket
local notation "Le" => VanishCloseLowActualLe
local notation "𝓟" => physicalCarrierAngularProfile
local notation "c₃" => (Real.sqrt (((2 * Real.pi) ^ (3 : ℕ))⁻¹))

variable {u v : CT → ℂ}

private theorem profile_apply (u : CT → ℂ) (x : FT) :
    𝓟 u x = (c₃ : ℂ) * scalarSpatialFourier u (x.1, (2 * Real.pi)⁻¹ • x.2) :=
  Complex.real_smul

private theorem measurable_profile (hu : Continuous u) (hc : HasCompactSupport u) :
    Measurable (𝓟 u) := by
  have h₁ : Measurable fun x : FT ↦ (x.1, (2 * Real.pi)⁻¹ • x.2) := by fun_prop
  have h := (memLp_scalarSpatialFourier_of_continuous hu hc).1.comp h₁
  rw [show 𝓟 u = fun x : FT ↦ (c₃ : ℂ) * scalarSpatialFourier u (x.1, (2 * Real.pi)⁻¹ • x.2) from
    funext (profile_apply u)]
  exact measurable_const.mul h

/-- The transform of a smooth compactly supported field has decay in the frequency. -/
theorem physicalCarrierAngularProfile_decay (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u) :
    VanishCloseLowActualDecay (𝓟 u) := by
  refine ⟨measurable_profile hu.continuous hc, fun t ↦ ?_⟩
  obtain ⟨-, A, hA, hb⟩ := exists_bracket_pow_norm_scalarSpatialFourier_le hu hc 4
  refine ⟨(2 * Real.pi) ^ (4 : ℕ) * (c₃ * A), fun ξ ↦ ?_⟩
  have hπ : 1 ≤ 2 * Real.pi := by linarith only [Real.two_le_pi]
  have h₁ : J ξ ≤ 2 * Real.pi * J ((2 * Real.pi)⁻¹ • ξ) :=
    japaneseBracket_le_mul_japaneseBracket_inv_smul hπ ξ
  have h₂ := pow_le_pow_left₀ (japaneseBracket_pos ξ).le h₁ 4
  rw [profile_apply, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  calc _ ≤ (2 * Real.pi * J ((2 * Real.pi)⁻¹ • ξ)) ^ (4 : ℕ) *
        (c₃ * ‖scalarSpatialFourier u (t, (2 * Real.pi)⁻¹ • ξ)‖) :=
        mul_le_mul_of_nonneg_right h₂ (by positivity)
    _ = (2 * Real.pi) ^ (4 : ℕ) * (c₃ * (J ((2 * Real.pi)⁻¹ • ξ) ^ (4 : ℕ) *
        ‖scalarSpatialFourier u (t, (2 * Real.pi)⁻¹ • ξ)‖)) := by ring
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hb t _) (Real.sqrt_nonneg _)) ?_
      positivity

/-- The transform of a smooth compactly supported field is bounded, uniformly in time. -/
theorem exists_physicalCarrierAngularProfile_le (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ x, ‖𝓟 u x‖ ≤ A := by
  obtain ⟨-, A, hA, hb⟩ := exists_bracket_pow_norm_scalarSpatialFourier_le hu hc 0
  refine ⟨c₃ * A, mul_nonneg (Real.sqrt_nonneg _) hA, fun x ↦ ?_⟩
  rw [profile_apply, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
  simpa only [pow_zero, one_mul] using hb x.1 ((2 * Real.pi)⁻¹ • x.2)

/-- The transform does not increase the `L²` norm of a continuous compactly supported field. -/
theorem physicalCarrierAngularProfile_le (hu : Continuous u) (hc : HasCompactSupport u) :
    Le 0 (𝓟 u) (scalarL2Norm u) := by
  obtain ⟨-, -, h₁, h₂⟩ := memLp_scalarSpatialFourier_of_continuous hu hc
  have h := physicalCarrierAngularProfile_weight u fun _ _ ↦ 1
  simp only [one_smul] at h
  have he : spatialFourierWeight 0 (𝓟 u) = 𝓟 u := by
    funext x
    rw [spatialFourierWeight, Real.rpow_zero, one_smul]
  refine ⟨measurable_profile hu hc, ?_, ?_⟩
  · rw [he]
    exact h.1.2 h₁
  · rw [he]
    exact (h.2.trans h₂).le

theorem physicalCarrierAngularProfile_add (hu : Continuous u) (huc : HasCompactSupport u)
    (hv : Continuous v) (hvc : HasCompactSupport v) (x : FT) :
    𝓟 (fun y ↦ u y + v y) x = 𝓟 u x + 𝓟 v x := by
  have h := congrFun (spatial_fourier_add hu huc hv hvc) (x.1, (2 * Real.pi)⁻¹ • x.2)
  rw [profile_apply, profile_apply, profile_apply, ← mul_add]
  exact congrArg _ h

/-- A factor which depends on the time only passes through the transform. -/
theorem physicalCarrierAngularProfile_smul (c : ℝ → ℂ) (u : CT → ℂ) (x : FT) :
    𝓟 (fun y ↦ c y.1 * u y) x = c x.1 * 𝓟 u x := by
  have h : scalarSpatialFourier (fun y ↦ c y.1 * u y) (x.1, (2 * Real.pi)⁻¹ • x.2) =
      c x.1 * scalarSpatialFourier u (x.1, (2 * Real.pi)⁻¹ • x.2) := by
    simp only [scalarSpatialFourier, Real.fourier_eq', Function.comp_apply]
    rw [← integral_const_mul]
    exact integral_congr_ae (.of_forall fun y ↦ by
      simp only [smul_eq_mul]
      exact mul_left_comm _ _ _)
  rw [profile_apply, profile_apply, h]
  ring

/-- A derivative in the position becomes a multiplication by the radian frequency. -/
theorem physicalCarrierAngularProfile_deriv (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u)
    (i : Fin 3) (x : FT) :
    𝓟 (scalarSpatialDeriv i u) x = Complex.I * ((x.2 i : ℂ) * 𝓟 u x) := by
  have h := scalarSpatialFourier_deriv hu hc i x.1 ((2 * Real.pi)⁻¹ • x.2)
  rw [profile_apply, profile_apply]
  change (c₃ : ℂ) * scalarSpatialFourier (fun y ↦ fderiv ℝ u y (scalarSpatialDirection i)) _ = _
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  rw [h, adjointSpatialDerivativeSymbol, PiLp.smul_apply, smul_eq_mul]
  push_cast
  field_simp

/-- The time derivative of the slices of the transform. -/
theorem hasDerivAt_physicalCarrierAngularProfile (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u)
    (t : ℝ) (ξ : Space) :
    HasDerivAt (fun s ↦ 𝓟 u (s, ξ)) (𝓟 (scalarTimeDeriv u) (t, ξ)) t := by
  have h := (hasDerivAt_scalarSpatialFourier_time hu hc t ((2 * Real.pi)⁻¹ • ξ)).const_mul (c₃ : ℂ)
  simp only [profile_apply]
  exact h

/-- The transform vanishes at the times at which the field vanishes. -/
theorem physicalCarrierAngularProfile_eq_zero {t : ℝ} (h : ∀ y, u (t, y) = 0) (ξ : Space) :
    𝓟 u (t, ξ) = 0 := by
  have h₁ : u ∘ scalarSliceMap t = 0 := funext fun y ↦ h _
  rw [profile_apply, scalarSpatialFourier, h₁, Real.fourier_eq']
  simp

end NLW
