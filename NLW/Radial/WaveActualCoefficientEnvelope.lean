module

public import NLW.Radial.WaveActualCoefficientPoint
public import NLW.Radial.WavePacketActualUniform
public import NLW.Angular.InitialProfile

import NLW.Angular.LineWave
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The derivatives of the envelopes from the leading coefficient

Section 3.4, (3.27): at `κ = 1` the incident wave of each direction is `a₀(y) cos ϑ` with `a₀ = D_*
χ_p / (Λ² N)`. Hence the envelope `χ_p` of a chart is a constant times one coefficient of the
leading fast profile, and the bounds of the derivatives of this profile bound the derivatives of
`χ_p`. The constant depends on `N`, `Λ` and the labels.
-/

public section

open Filter Set
open scoped ContDiff Topology

namespace NLW

variable {a aStar J D d : ℝ} {N Λ : ℕ}

private noncomputable def cosCoeff (φ : ℝ) : ℂ :=
  AddCircle.fourierCoeffOn Real.two_pi_pos (fun t : ℝ => ((Real.cos (t + φ) : ℝ) : ℂ)) 1

private theorem cosCoeff_ne_zero (φ : ℝ) : cosCoeff φ ≠ 0 := by
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  have h₁ (x : ℝ) : AddCircle.fourier (-1) (x : AddCircle (2 * Real.pi - 0)) •
      ((Real.cos (x + φ) : ℝ) : ℂ) =
      Complex.exp (Complex.I * φ) / 2 +
        Complex.exp (-(Complex.I * φ)) / 2 * Complex.exp (-2 * Complex.I * x) := by
    have h₂ : AddCircle.fourier (-1) (x : AddCircle (2 * Real.pi - 0)) =
        Complex.exp (-(Complex.I * x)) := by
      rw [AddCircle.fourier_coe_apply]
      congr 1
      push_cast
      field_simp
      ring
    rw [h₂, smul_eq_mul, Complex.ofReal_cos, Complex.cos, mul_div_assoc', mul_add,
      ← Complex.exp_add, ← Complex.exp_add, div_mul_eq_mul_div, ← Complex.exp_add, ← add_div]
    push_cast
    ring_nf
  have h₂ : ∫ x in (0 : ℝ)..(2 * Real.pi), Complex.exp (-2 * Complex.I * x) = 0 := by
    rw [integral_exp_mul_complex (by simp)]
    have h₃ : Complex.exp (-2 * Complex.I * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
      rw [show -2 * Complex.I * ((2 * Real.pi : ℝ) : ℂ) = ((-2 : ℤ) : ℂ) *
        (2 * Real.pi * Complex.I) by push_cast; ring]
      exact Complex.exp_int_mul_two_pi_mul_I (-2)
    rw [h₃, Complex.ofReal_zero, mul_zero, Complex.exp_zero, sub_self, zero_div]
  have h : cosCoeff φ = Complex.exp (Complex.I * φ) / 2 := by
    rw [cosCoeff, AddCircle.fourierCoeffOn_eq_integral]
    simp_rw [h₁]
    rw [intervalIntegral.integral_add intervalIntegrable_const
      (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_const_mul, h₂, mul_zero, add_zero, intervalIntegral.integral_const,
      sub_zero, smul_smul, one_div, inv_mul_cancel₀ Real.two_pi_pos.ne', one_smul]
  rw [h]
  exact div_ne_zero (Complex.exp_ne_zero _) two_ne_zero

/-- The envelope from one coefficient of the leading profile at `κ = 1`. -/
private theorem exists_envelope_eq (labels : IncidentLabels N Λ) (hN : 0 < N) (hΛ : 0 < Λ)
    (i : AngularIndex N) : ∃ c : ℂ, ∀ {a : ℝ} (ha : a ≤ 1) {lam : ℝ × ℝ → ℝ}
      (p : InitialProfile a labels lam) (y : ℝ × ℝ),
        (lam y : ℂ) = c * p.F0 ⟨(1, y), ha, mem_univ _⟩ (labels.q i) := by
  let s : ℂ := -(2 : ℂ) * Complex.I * ((quadValue (labels.q i).2 / (labels.d : ℝ) : ℝ) : ℂ)
  let b : ℝ := 245760 / ((Λ : ℝ) ^ 2 * N)
  have hN₀ : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have hΛ₀ : (Λ : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hΛ.ne'
  have hb : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by positivity)
  refine ⟨s * (cosCoeff (angularOffset N i))⁻¹ * (b : ℂ)⁻¹, fun {a} ha {lam} p y => ?_⟩
  have hc := cosCoeff_ne_zero (angularOffset N i)
  have h₁ := p.mask_line_F0 i ⟨(1, y), ha, mem_univ _⟩ (labels.q i)
  rw [SlowProfile.mask_apply, indicator_of_mem
    (show labels.q i ∈ range (fun k : ℤ ↦ k • labels.q i) from ⟨1, one_smul ℤ _⟩),
    latticeRadialPrimitive] at h₁
  have h₂ : incidentLineCoefficients labels i (incidentWave N Λ lam i) 1 y (angularOffset N i)
      (labels.q i) = (b : ℂ) * lam y * cosCoeff (angularOffset N i) := by
    have h₃ := incident_line_coefficients_apply_zsmul labels i (incidentWave N Λ lam i) 1 y
      (angularOffset N i) 1
    rw [one_smul] at h₃
    have h₄ : (fun t : ℝ => ((incidentWave N Λ lam i (1, y, t + angularOffset N i) : ℝ) : ℂ)) =
        fun t => ((b : ℂ) * lam y) * ((Real.cos (t + angularOffset N i) : ℝ) : ℂ) := by
      funext t
      have h₅ : incidentWave N Λ lam i (1, y, t + angularOffset N i) =
          b * lam y * Real.cos (t + angularOffset N i) := by
        rw [incidentWave, burgWave_one, incidentAmplitude]
        change _ = 245760 / ((Λ : ℝ) ^ 2 * N) * lam y * _
        ring
      rw [h₅, Complex.ofReal_mul, Complex.ofReal_mul]
    rw [h₃, h₄, AddCircle.fourierCoeffOn_const_mul]
    rfl
  have hs : s ≠ 0 := by
    have h₃ : quadValue (labels.q i).2 / (labels.d : ℝ) = angularRadial N Λ i := labels.radial_eq i
    have h₄ : 0 < angularRadial N Λ i :=
      (div_pos (pow_pos (Nat.cast_pos.2 hΛ) 2) (by norm_num : (0 : ℝ) < 32)).trans_le
        (angular_radial_bounds hN Λ i).1
    change -(2 : ℂ) * Complex.I * ((quadValue (labels.q i).2 / (labels.d : ℝ) : ℝ) : ℂ) ≠ 0
    rw [h₃]
    exact mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero)
      (Complex.ofReal_ne_zero.2 h₄.ne')
  change p.F0 _ (labels.q i) = incidentLineCoefficients labels i (incidentWave N Λ lam i) 1 y
    (angularOffset N i) (labels.q i) / s at h₁
  rw [h₁, h₂]
  field_simp

/-- The derivatives of the envelope of a chart are bounded by the seminorms of the leading fast
profile at `κ = 1`, with a constant which depends on `N`, `Λ` and the labels. -/
theorem exists_waveActual_envelope_jets (labels : IncidentLabels N Λ) (hN : 0 < N)
    (hΛ : 0 < Λ) : ∃ C ≥ (0 : ℝ), ∀ {a : ℝ} (ha : a < 1) {lam : ℝ × ℝ → ℝ}
      (p : InitialProfile a labels lam), RapidProfile a univ p.F0.representative →
      ∀ (n : ℕ) (y : ℝ × ℝ), ‖iteratedFDeriv ℝ n lam y‖ ≤
        C * p.F0.jetSeminorm n 0 ⟨(1, y), ha.le, mem_univ _⟩ := by
  let i : AngularIndex N := .inl ⟨0, hN⟩
  obtain ⟨c, hc⟩ := exists_envelope_eq labels hN hΛ i
  let L : ℂ →L[ℝ] ℝ := Complex.reCLM.comp (c • ContinuousLinearMap.id ℝ ℂ)
  refine ⟨‖L‖, norm_nonneg _, fun {a} ha {lam} p hF n y => ?_⟩
  let z : profileDomain a := ⟨(1, y), ha.le, mem_univ _⟩
  let g : ProfilePoint → ℂ := fun z => p.F0.representative z (labels.q i)
  have hnb : profileDomain a ∈ 𝓝 ((1, y) : ProfilePoint) :=
    prod_mem_nhds (Ici_mem_nhds ha) univ_mem
  have hg : ContDiffAt ℝ ∞ g (1, y) := (hF.1 (labels.q i)).contDiffAt hnb
  let T : ℝ × ℝ →L[ℝ] ProfilePoint := ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)
  have hT (y : ℝ × ℝ) : T y + (1, 0) = (1, y) := by
    change ((0 + 1, y + 0) : ProfilePoint) = _
    rw [zero_add, add_zero]
  have h₁ : lam = fun y => (L ∘ g) (T y + (1, 0)) := by
    funext u
    rw [hT]
    change lam u = (c * p.F0.representative (1, u) (labels.q i)).re
    have h₂ := hc ha.le p u
    rw [← p.F0.representative_apply] at h₂
    rw [← h₂, Complex.ofReal_re]
  have hLg : ContDiffAt ℝ ∞ (L ∘ g) (T y + (1, 0)) := by
    rw [hT]
    exact L.contDiff.contDiffAt.comp _ hg
  have h₂ : ‖T‖ ≤ 1 := ContinuousLinearMap.norm_inr_le_one ℝ ℝ (ℝ × ℝ)
  have h₃ : ‖iteratedFDeriv ℝ n lam y‖ ≤ ‖iteratedFDeriv ℝ n (L ∘ g) (1, y)‖ := by
    rw [h₁]
    refine (WaveActualJet.norm_iteratedFDeriv_comp_le hLg n).trans ?_
    rw [hT]
    exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) h₂)
  refine h₃.trans ((L.norm_iteratedFDeriv_comp_left hg (by simp)).trans
    (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)))
  have h₄ := (hF.summable_jet_seminorm n 0 (z := (1, y)) ⟨ha.le, mem_univ _⟩).le_tsum (labels.q i)
    fun q _ => mul_nonneg (pow_nonneg (zero_le_one.trans (one_le_lattice_weight q)) _)
      (norm_nonneg _)
  rw [pow_zero, one_mul, iteratedFDerivWithin_eq_iteratedFDeriv (uniqueDiffOn_profile_domain a)
    (hg.of_le (by simp)) ⟨ha.le, mem_univ _⟩] at h₄
  exact h₄

end NLW
