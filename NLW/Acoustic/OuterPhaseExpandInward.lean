module

public import NLW.Acoustic.OuterPhaseExpandSine
public import NLW.Angular.InitialProfile
import NLW.Angular.BurgersTheorem
import NLW.Angular.LineWave
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The leading inward potential as a sum of explicit waves

Proposition 3.9(i), the function `G̃₀` with `2 ∂_x G̃₀ = q^in`, where `x` is the variable `z` of the
paper. The leading coefficient of the inward series is defined by its Fourier coefficients. It is
the sum over the incident waves of an explicit function of the slow variables and of the phase `ϑᵢ =
mᵢ · Θ + φᵢ - λᵢ x`, the zero-mean primitive of the wave divided by `-2 λᵢ`. This file identifies
the coefficients of one incident line; the sum formula is `re_reconstruct_leading` in
`OuterPhaseExpandReal`.
-/

public section

noncomputable section

open Set
open scoped BigOperators ContDiff Topology

namespace NLW

variable {N Λ : ℕ} {lam : ℝ × ℝ → ℝ} {i : AngularIndex N}

/-- The amplitude `aᵢ (y - (κ - 1) vᵢ)` at the foot of the characteristic of the wave `i`. -/
@[expose] def outerPhaseExpandAmplitude (N Λ : ℕ) (lam : ℝ × ℝ → ℝ) (i : AngularIndex N) (κ : ℝ)
    (y : ℝ × ℝ) : ℝ :=
  incidentAmplitude N Λ lam (y - (κ - 1) • incidentVelocity N Λ i)

/-- The displacement `nᵢ aᵢ ∫ bᵢ² t² exp (-bᵢ (t - 1)) dt` of the characteristic angle. -/
@[expose] def outerPhaseExpandShift (N Λ : ℕ) (lam : ℝ × ℝ → ℝ) (i : AngularIndex N) (κ : ℝ)
    (y : ℝ × ℝ) : ℝ :=
  angularTemporal N i * outerPhaseExpandAmplitude N Λ lam i κ y *
    burgIntegral (angularDamping N Λ i) κ

/-- The leading potential of the incident wave `i`, the zero-mean primitive of the wave in its phase
divided by `-2 sᵢ`. -/
@[expose] def outerPhaseExpandPotential (N Λ : ℕ) (lam : ℝ × ℝ → ℝ) (i : AngularIndex N)
    (p : ℝ × (ℝ × ℝ) × ℝ) : ℝ :=
  -(outerPhaseExpandAmplitude N Λ lam i p.1 p.2.1 * Real.exp (-angularDamping N Λ i * (p.1 - 1)) *
    outerPhaseExpandSine (outerPhaseExpandShift N Λ lam i p.1 p.2.1, p.2.2)) /
      (2 * angularRadial N Λ i)

theorem incidentWave_eq (κ : ℝ) (y : ℝ × ℝ) (z : ℝ) : incidentWave N Λ lam i (κ, y, z) =
    outerPhaseExpandAmplitude N Λ lam i κ y *
      Real.cos (burgInverse (outerPhaseExpandShift N Λ lam i κ y, z)) *
        Real.exp (-angularDamping N Λ i * (κ - 1)) := rfl

/-- The derivative in the phase is `-qᵢ / (2 sᵢ)`. -/
theorem hasDerivAt_outerPhaseExpandPotential {κ : ℝ} {y : ℝ × ℝ}
    (h : |outerPhaseExpandShift N Λ lam i κ y| < 1) (z : ℝ) :
    HasDerivAt (fun z ↦ outerPhaseExpandPotential N Λ lam i (κ, y, z))
      (-(incidentWave N Λ lam i (κ, y, z) / (2 * angularRadial N Λ i))) z := by
  have h₁ := (((hasDerivAt_outerPhaseExpandSine h z).const_mul
    (outerPhaseExpandAmplitude N Λ lam i κ y * Real.exp (-angularDamping N Λ i * (κ - 1)))).neg).div_const
      (2 * angularRadial N Λ i)
  refine h₁.congr_deriv ?_
  rw [incidentWave_eq]
  ring

theorem periodic_outerPhaseExpandPotential {κ : ℝ} {y : ℝ × ℝ}
    (h : |outerPhaseExpandShift N Λ lam i κ y| < 1) :
    Function.Periodic (fun z ↦ outerPhaseExpandPotential N Λ lam i (κ, y, z)) (2 * Real.pi) := by
  intro z
  have h₁ := periodic_outerPhaseExpandSine h z
  simp only [outerPhaseExpandPotential] at h₁ ⊢
  rw [h₁]

theorem contDiff_outerPhaseExpandPotential_angle {κ : ℝ} {y : ℝ × ℝ}
    (h : |outerPhaseExpandShift N Λ lam i κ y| < 1) :
    ContDiff ℝ ∞ fun z ↦ outerPhaseExpandPotential N Λ lam i (κ, y, z) := by
  have h₁ : ContDiff ℝ ∞ fun z : ℝ ↦
      outerPhaseExpandSine (outerPhaseExpandShift N Λ lam i κ y, z) :=
    contDiff_iff_contDiffAt.mpr fun z ↦ (contDiffAt_outerPhaseExpandSine
      (p := (outerPhaseExpandShift N Λ lam i κ y, z)) h).comp z (contDiffAt_const.prodMk contDiffAt_id)
  have h₂ : (fun z ↦ outerPhaseExpandPotential N Λ lam i (κ, y, z)) = fun z ↦
      -(outerPhaseExpandAmplitude N Λ lam i κ y * Real.exp (-angularDamping N Λ i * (κ - 1)) *
        outerPhaseExpandSine (outerPhaseExpandShift N Λ lam i κ y, z)) /
          (2 * angularRadial N Λ i) := rfl
  rw [h₂]
  exact ((contDiff_const.mul h₁).neg).div_const _

theorem integral_outerPhaseExpandPotential {κ : ℝ} {y : ℝ × ℝ}
    (h : |outerPhaseExpandShift N Λ lam i κ y| < 1) :
    (∫ z in (0 : ℝ)..2 * Real.pi, outerPhaseExpandPotential N Λ lam i (κ, y, z)) = 0 := by
  simp only [outerPhaseExpandPotential]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_neg,
    intervalIntegral.integral_const_mul, integral_outerPhaseExpandSine h, mul_zero, neg_zero, zero_div]

/-- The normalized radial primitive of the coefficients of a wave on its line consists of the
coefficients of the potential of the wave. -/
theorem latticeRadialPrimitive_incidentLine (labels : IncidentLabels N Λ) (hs : angularRadial N Λ i ≠ 0)
    {κ : ℝ} {y : ℝ × ℝ} (h : |outerPhaseExpandShift N Λ lam i κ y| < 1) (φ : ℝ) :
    latticeRadialPrimitive labels.d
      (incidentLineCoefficients labels i (incidentWave N Λ lam i) κ y φ) =
        lineWaveCoefficients (labels.q i)
          fun t ↦ (outerPhaseExpandPotential N Λ lam i (κ, y, t + φ) : ℂ) := by
  have hne := labels.angular_ne_zero i
  set f : ℝ → ℂ := fun t ↦ (outerPhaseExpandPotential N Λ lam i (κ, y, t + φ) : ℂ) with hf
  set g : ℝ → ℂ := fun t ↦ (incidentWave N Λ lam i (κ, y, t + φ) : ℂ) with hg
  set s := angularRadial N Λ i
  have hfg (t : ℝ) : HasDerivAt f (-(g t / (2 * s))) t := by
    have h₁ := ((hasDerivAt_outerPhaseExpandPotential h (t + φ)).comp_add_const t φ).ofReal_comp
    refine h₁.congr_deriv ?_
    simp only [hg, Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat, s]
  have hfper : Function.Periodic f (2 * Real.pi) := fun t ↦ by
    have h₁ := periodic_outerPhaseExpandPotential h (t + φ)
    simp only [hf]
    rw [add_right_comm]
    exact congrArg _ h₁
  have hgc : Continuous fun t ↦ -(g t / (2 * s)) := by
    have h₁ : Continuous g := Complex.continuous_ofReal.comp ((by
      have h₂ : ContDiff ℝ ∞ fun z ↦ outerPhaseExpandPotential N Λ lam i (κ, y, z) :=
        contDiff_outerPhaseExpandPotential_angle h
      have h₃ : (fun z ↦ incidentWave N Λ lam i (κ, y, z)) = fun z ↦
          -(2 * s) * deriv (fun z ↦ outerPhaseExpandPotential N Λ lam i (κ, y, z)) z := by
        funext z
        rw [(hasDerivAt_outerPhaseExpandPotential h z).deriv, neg_mul_neg,
          mul_div_cancel₀ _ (mul_ne_zero two_ne_zero hs)]
      rw [h₃]
      exact continuous_const.mul (h₂.continuous_deriv (by simp)) :
        Continuous fun z ↦ incidentWave N Λ lam i (κ, y, z)).comp (continuous_id.add continuous_const))
    exact (h₁.div_const _).neg
  have hcoef (k : ℤ) : AddCircle.fourierCoeffOn Real.two_pi_pos g k =
      (-(2 : ℂ) * Complex.I * ((k * s : ℝ) : ℂ)) * AddCircle.fourierCoeffOn Real.two_pi_pos f k := by
    have hlin : AddCircle.fourierCoeffOn Real.two_pi_pos (fun t ↦ -(g t / (2 * s))) k =
        -(AddCircle.fourierCoeffOn Real.two_pi_pos g k / (2 * s)) := by
      have h₁ : (fun t ↦ -(g t / (2 * s))) = fun t ↦ (-(1 / (2 * (s : ℂ)))) • g t := by
        funext t
        rw [smul_eq_mul]
        ring
      rw [h₁, AddCircle.fourierCoeffOn_eq_integral, AddCircle.fourierCoeffOn_eq_integral]
      simp only [smul_comm _ (-(1 / (2 * (s : ℂ))))]
      rw [intervalIntegral.integral_smul, smul_comm, smul_eq_mul]
      ring
    have hs' : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs
    rcases eq_or_ne k 0 with rfl | hk
    · -- The wave has zero mean, as the derivative of a periodic function.
      have h₁ : (∫ t in (0 : ℝ)..2 * Real.pi, -(g t / (2 * s))) = 0 := by
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hfg t)
          (hgc.intervalIntegrable _ _)]
        have h₂ := hfper 0
        rw [zero_add] at h₂
        rw [h₂, sub_self]
      have h₃ : AddCircle.fourierCoeffOn Real.two_pi_pos (fun t ↦ -(g t / (2 * s))) 0 = 0 := by
        rw [AddCircle.fourierCoeffOn_eq_integral]
        simp only [neg_zero, AddCircle.fourier_zero, one_smul, h₁, smul_zero]
      rw [hlin, neg_eq_zero, div_eq_zero_iff] at h₃
      rw [h₃.resolve_right (mul_ne_zero two_ne_zero hs')]
      simp
    · have h₁ := AddCircle.fourierCoeffOn_of_hasDerivAt Real.two_pi_pos hk (fun t _ ↦ hfg t)
        (hgc.intervalIntegrable _ _)
      have h₂ := hfper 0
      rw [zero_add] at h₂
      rw [h₂, sub_self, mul_zero, zero_sub, hlin] at h₁
      have hk' : (k : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hk
      have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      rw [h₁]
      push_cast
      field_simp
      ring_nf
  funext r
  by_cases hr : r ∈ range fun k : ℤ ↦ k • labels.q i
  · obtain ⟨k, rfl⟩ := hr
    change latticeRadialPrimitive labels.d _ (k • labels.q i) = lineWaveCoefficients _ _ (k • labels.q i)
    rw [latticeRadialPrimitive, incident_line_coefficients_apply_zsmul,
      line_wave_coefficients_apply_zsmul hne]
    have h₁ : quadValue (k • labels.q i).2 / (labels.d : ℝ) = k * s := by
      change quadValue (k • (labels.q i).2) / (labels.d : ℝ) = _
      rw [quad_value_zsmul, mul_div_assoc, labels.radial_eq i]
    rw [h₁]
    change AddCircle.fourierCoeffOn Real.two_pi_pos g k / _ = _
    rw [hcoef k]
    rcases eq_or_ne k 0 with rfl | hk
    · -- The potential has zero mean.
      have h₂ : (∫ t in (0 : ℝ)..2 * Real.pi, f t) = 0 := by
        have h₃ := periodic_outerPhaseExpandPotential h
        rw [hf, intervalIntegral.integral_ofReal, intervalIntegral.integral_comp_add_right
          (fun t ↦ outerPhaseExpandPotential N Λ lam i (κ, y, t)) φ, zero_add]
        have h₄ := h₃.intervalIntegral_add_eq φ 0
        rw [zero_add, integral_outerPhaseExpandPotential h, add_comm] at h₄
        rw [h₄, Complex.ofReal_zero]
      have h₃ : AddCircle.fourierCoeffOn Real.two_pi_pos f 0 = 0 := by
        rw [AddCircle.fourierCoeffOn_eq_integral]
        simp only [neg_zero, AddCircle.fourier_zero, one_smul, h₂, smul_zero]
      rw [h₃, mul_zero, zero_div]
    · refine mul_div_cancel_left₀ _ (mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) ?_)
      exact Complex.ofReal_ne_zero.mpr (mul_ne_zero (Int.cast_ne_zero.mpr hk) hs)
  · have h₁ : incidentLineCoefficients labels i (incidentWave N Λ lam i) κ y φ r = 0 :=
      line_embedding_apply_of_not_mem_range _ hr
    have h₂ : lineWaveCoefficients (labels.q i) f r = 0 := line_embedding_apply_of_not_mem_range _ hr
    rw [latticeRadialPrimitive, h₁, zero_div, h₂]

end NLW
