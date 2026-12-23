module

public import NLW.Angular.ForcedBoundary
public import NLW.Angular.IncidentSplit

import NLW.Angular.CircleReconstruction
import Mathlib.Tactic.NormNum

/-! # Solving the projected equation on an incident line

The primitive harmonic coefficients of the masked source are synthesized on the
actual angular cover. The zero-data solution is extracted on the same cover.
-/

public section

open Set
open scoped ComplexConjugate ContDiff Interval

namespace NLW

/-- Zero mean is preserved using continuity of the forcing on the closed profile
domain and non-crossing along the integration interval. -/
theorem integral_forcedBurgWave_eq_zero_of_continuousOn
    {b n κ₀ κ : ℝ} {v y : ℝ × ℝ} {a : ℝ × ℝ → ℝ}
    {F : ℝ × (ℝ × ℝ) × ℝ → ℝ} {M : ℕ}
    (hκ : κ₀ ≤ κ) (hF : ContinuousOn F (Ici κ₀ ×ˢ univ))
    (hnc : ∀ s ∈ Icc κ₀ κ, |n * a (y - (κ - 1) • v) * burgIntegral b s| < 1)
    (hper : ∀ s ∈ Ici κ₀, ∀ z,
      Function.Periodic (fun θ ↦ F (s, z, θ)) (2 * Real.pi * (M : ℝ)))
    (hmean : ∀ s ∈ Icc κ₀ κ,
      (∫ θ in (0 : ℝ)..2 * Real.pi * (M : ℝ), F (s, y - (κ - 1) • v + (s - 1) • v, θ)) = 0) :
    (∫ θ in (0 : ℝ)..2 * Real.pi * (M : ℝ), forcedBurgWave b n κ₀ v a F (κ, y, θ)) = 0 := by
  let E (x : ℝ × (ℝ × ℝ) × ℝ) := (max κ₀ x.1, x.2)
  let G := F ∘ E
  have hE : Continuous E := (continuous_const.max continuous_fst).prodMk continuous_snd
  have hG : Continuous G := continuousOn_univ.mp <|
    hF.comp hE.continuousOn (fun x _ ↦ ⟨le_max_left κ₀ x.1, mem_univ _⟩)
  have heval {s : ℝ} (hs : κ₀ ≤ s) (z : ℝ × ℝ) (θ : ℝ) :
      G (s, z, θ) = F (s, z, θ) := by
    simp only [G, E, Function.comp_apply, max_eq_right hs]
  have hwave (θ : ℝ) :
      forcedBurgWave b n κ₀ v a F (κ, y, θ) = forcedBurgWave b n κ₀ v a G (κ, y, θ) := by
    unfold forcedBurgWave forcedBurgCharacteristic dampedIntegral
    dsimp only
    congr 1
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le hκ] at hs
    simp only [burgCharacteristic, heval hs.1]
  calc
    _ = ∫ θ in (0 : ℝ)..2 * Real.pi * (M : ℝ), forcedBurgWave b n κ₀ v a G (κ, y, θ) :=
      intervalIntegral.integral_congr fun θ _ ↦ hwave θ
    _ = 0 := integral_forcedBurgWave_eq_zero hκ hG hnc
      (fun s z ↦ hper (max κ₀ s) (le_max_left _ _) z)
      (fun s hs ↦ by simpa only [heval hs.1] using hmean s hs)

/-- The zero Fourier mode of the covered solution vanishes for zero-mean
forcing on the closed profile domain. -/
theorem covered_line_coefficients_forcedBurgWave_zero_of_continuousOn
    {b n κ₀ κ φ : ℝ} {v y : ℝ × ℝ} {a : ℝ × ℝ → ℝ}
    {F : ℝ × (ℝ × ℝ) × ℝ → ℝ} {p : WaveLattice} {M : ℕ}
    (hp : p.1 ≠ 0) (hM : 0 < M) (hκ : κ₀ ≤ κ)
    (hF : ContinuousOn F (Ici κ₀ ×ˢ univ))
    (hnc : ∀ s ∈ Icc κ₀ κ, |n * a (y - (κ - 1) • v) * burgIntegral b s| < 1)
    (hper : ∀ s ∈ Ici κ₀, ∀ z,
      Function.Periodic (fun θ ↦ F (s, z, θ)) (2 * Real.pi * (M : ℝ)))
    (hmean : ∀ s ∈ Icc κ₀ κ,
      (∫ θ in (0 : ℝ)..2 * Real.pi * (M : ℝ), F (s, y - (κ - 1) • v + (s - 1) • v, θ)) = 0) :
    coveredLineCoefficients p M φ (forcedBurgWave b n κ₀ v a F) (κ, y) 0 = 0 := by
  let Q (θ : ℝ) := forcedBurgWave b n κ₀ v a F (κ, y, θ)
  have hQper : Function.Periodic Q (2 * Real.pi * (M : ℝ)) := by
    simpa only [Q, Int.cast_natCast] using
      periodic_forcedBurgWave_of_Icc (m := (M : ℤ)) hκ (hnc κ ⟨hκ, le_rfl⟩)
        (fun s hs z ↦ by simpa only [Int.cast_natCast] using hper s hs.1 z)
  have hzero : (∫ θ in (0 : ℝ)..2 * Real.pi * (M : ℝ), Q θ) = 0 :=
    integral_forcedBurgWave_eq_zero_of_continuousOn hκ hF hnc hper hmean
  rw [coveredLineCoefficients, ← zero_zsmul p]
  rw [line_wave_coefficients_apply_zsmul hp]
  apply (fourierCoeffOn_zero_eq_zero_iff Real.two_pi_pos _).2
  change (∫ θ in (0 : ℝ)..(2 * Real.pi), (Q ((M : ℝ) * θ + φ) : ℂ)) = 0
  rw [intervalIntegral.integral_ofReal, intervalIntegral.integral_comp_mul_add Q
    (Nat.cast_ne_zero.mpr hM.ne') φ, mul_zero, zero_add, mul_comm (M : ℝ) (2 * Real.pi),
    add_comm (2 * Real.pi * (M : ℝ)) φ, hQper.intervalIntegral_add_eq φ 0, zero_add,
    hzero, smul_zero, Complex.ofReal_zero]

/-- A common initial-time range gives non-crossing for every incident mode and
every envelope taking values in the unit interval. The range is independent of
the envelope and of the forcing. -/
theorem exists_incident_line_noncrossing_slab {N Λ : ℕ}
    (hΛ : 4 ≤ Λ) (hN : 56033280 ≤ N) :
    ∃ δ > (0 : ℝ), ∀ κ₀ : ℝ, 1 - δ ≤ κ₀ →
      ∀ lam : ℝ × ℝ → ℝ, (∀ y, lam y ∈ Icc (0 : ℝ) 1) →
      ∀ (i : AngularIndex N) (s : ℝ), s ∈ Ici κ₀ → ∀ y₀,
        |angularTemporal N i * incidentAmplitude N Λ lam y₀ *
          burgIntegral (angularDamping N Λ i) s| < 1 := by
  have hΛ' : (4 : ℝ) ≤ Λ := by exact_mod_cast hΛ
  have hΛpos : (0 : ℝ) < Λ := (by norm_num : (0 : ℝ) < 4).trans_le hΛ'
  have hNpos : 0 < N := (by decide : 0 < (56033280 : ℕ)).trans_le hN
  have hden : 0 < (Λ : ℝ) ^ 2 * (N : ℝ) := mul_pos (pow_pos hΛpos 2) (Nat.cast_pos.mpr hNpos)
  obtain ⟨δ, hδ, hquarter⟩ := exists_incident_common_slab hΛ' hN
  refine ⟨δ, hδ, fun κ₀ hκ₀ lam hlam i s hs y₀ ↦ ?_⟩
  have hamp : |incidentAmplitude N Λ lam y₀| ≤ 245760 / ((Λ : ℝ) ^ 2 * (N : ℝ)) := by
    rw [incidentAmplitude, abs_div, abs_of_pos hden, abs_mul,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 245760), abs_of_nonneg (hlam y₀).1]
    exact div_le_div_of_nonneg_right
      (mul_le_of_le_one_right (by norm_num) (hlam y₀).2) hden.le
  exact (hquarter i hamp (hκ₀.trans hs)).trans_lt (by norm_num)

namespace IncidentLabels

variable {N Λ : ℕ} (labels : IncidentLabels N Λ) (i : AngularIndex N)

/-- The punctured incident mask in the normalized transport equation. -/
@[expose] noncomputable def incidentLineSource (f : ProfilePoint → WaveLattice → ℂ) :
    ProfilePoint → WaveLattice → ℂ :=
  fun z r ↦ (↑(-angularDamping N Λ i) : ℂ) * (labels.incidentResonances i).indicator (f z) r

/-- The velocity coefficients on the primitive incident line. The input is in
projected residual units, so the covered forcing uses the normalizing factor `-b`. -/
@[expose] noncomputable def incidentLineSolution (κ₀ φ : ℝ) (lam : ℝ × ℝ → ℝ)
    (f : ProfilePoint → WaveLattice → ℂ) : ProfilePoint → WaveLattice → ℂ :=
  coveredLineCoefficients (labels.primitiveGenerator i) (labels.primitiveMultiplicity i) φ
    (forcedBurgWave (angularDamping N Λ i) (angularTemporal N i) κ₀ (incidentVelocity N Λ i)
      (incidentAmplitude N Λ lam)
      (lineForcing (labels.primitiveGenerator i) (labels.primitiveMultiplicity i) φ
        (labels.incidentLineSource i f)))

variable {κ₀ κ φ : ℝ} {y : ℝ × ℝ} {lam : ℝ × ℝ → ℝ} {S : Set (ℝ × ℝ)}
  {f : ProfilePoint → WaveLattice → ℂ}

private theorem rapid_incidentLineSource (hf : RapidProfile κ₀ S f) :
    RapidProfile κ₀ S (labels.incidentLineSource i f) :=
  (labels.rapid_profile_incident_indicator hf i).smul _

private theorem conj_symmetric_incidentLineSource {z : ProfilePoint}
    (hf : LatticeConjSymmetric (f z)) :
    LatticeConjSymmetric (labels.incidentLineSource i f z) := by
  intro r
  have hr := labels.latticeConjSymmetric_incident_indicator hf i r
  simp only [incidentLineSource, hr, map_mul, Complex.conj_ofReal]

private theorem incidentLineSource_zero (z : ProfilePoint) :
    labels.incidentLineSource i f z 0 = 0 := by
  have h : (0 : WaveLattice) ∉ labels.incidentResonances i := fun h ↦ h.1.1 rfl
  simp only [incidentLineSource, indicator_of_notMem h, mul_zero]

/-- The covered solution has zero initial coefficients at every lattice mode. -/
@[simp] theorem incidentLineSolution_initial :
    labels.incidentLineSolution i κ₀ φ lam f (κ₀, y) = 0 := by
  unfold incidentLineSolution
  exact covered_line_coefficients_forcedBurgWave_initial ..

/-- Every time slice has conjugate-symmetric lattice coefficients. -/
theorem conj_symmetric_incidentLineSolution :
    LatticeConjSymmetric (labels.incidentLineSolution i κ₀ φ lam f (κ, y)) := by
  unfold incidentLineSolution coveredLineCoefficients
  exact lattice_conj_symmetric_line_wave_coefficients
    (labels.primitive_generator_angular_ne_zero i) (fun _ ↦ Complex.ofReal_im _)

/-- The constant coefficient stays zero under the non-crossing condition on the
integration interval. -/
theorem incidentLineSolution_zero (hf : RapidProfile κ₀ S f)
    (hreal : ∀ z ∈ profileDomain κ₀, LatticeConjSymmetric (f z)) (hκ : κ₀ ≤ κ)
    (hsmall : ∀ s ∈ Icc κ₀ κ, ∀ y₀,
      |angularTemporal N i * incidentAmplitude N Λ lam y₀ *
        burgIntegral (angularDamping N Λ i) s| < 1) :
    labels.incidentLineSolution i κ₀ φ lam f (κ, y) 0 = 0 := by
  have hp := labels.primitive_generator_angular_ne_zero i
  have hM := labels.primitive_multiplicity_pos i
  have hf' := labels.rapid_incidentLineSource i hf
  unfold incidentLineSolution
  refine covered_line_coefficients_forcedBurgWave_zero_of_continuousOn hp hM hκ
    (contDiffOn_lineForcing hf' hp hM).continuousOn (fun s hs ↦ hsmall s hs _)
    (fun s _ z ↦ periodic_lineForcing (z := (s, z)) hM) ?_
  intro s hs
  have hz : (s, y - (κ - 1) • incidentVelocity N Λ i + (s - 1) • incidentVelocity N Λ i) ∈
      profileDomain κ₀ := ⟨hs.1, mem_univ _⟩
  exact integral_lineForcing_eq_zero hf' hp hM hz
    (labels.conj_symmetric_incidentLineSource i (hreal _ hz)) (labels.incidentLineSource_zero i _)

/-- Every nonzero coefficient of the solution is on the punctured incident line. -/
theorem support_incidentLineSolution (hf : RapidProfile κ₀ S f)
    (hreal : ∀ z ∈ profileDomain κ₀, LatticeConjSymmetric (f z)) (hκ : κ₀ ≤ κ)
    (hsmall : ∀ s ∈ Icc κ₀ κ, ∀ y₀,
      |angularTemporal N i * incidentAmplitude N Λ lam y₀ *
        burgIntegral (angularDamping N Λ i) s| < 1) :
    Function.support (labels.incidentLineSolution i κ₀ φ lam f (κ, y)) ⊆
      labels.incidentResonances i := by
  intro r hr
  have hrange : r ∈ range (fun k : ℤ ↦ k • labels.primitiveGenerator i) :=
    support_line_embedding_subset _ _ hr
  obtain ⟨k, rfl⟩ := hrange
  apply labels.primitive_harmonic_mem_incident_resonances i
  rintro rfl
  change (0 : ℤ) • labels.primitiveGenerator i ∈ Function.support _ at hr
  rw [zero_smul] at hr
  exact hr (labels.incidentLineSolution_zero i hf hreal hκ hsmall)

/-- The projected residual of the covered solution is exactly the incident mask
of the input at every mode, including at the initial time. -/
theorem incidentLineSolution_projected_residual (hN : 0 < N) (hΛ : 0 < Λ)
    (hlam : ContDiff ℝ ∞ lam) (hf : RapidProfile κ₀ S f)
    (hreal : ∀ z ∈ profileDomain κ₀, LatticeConjSymmetric (f z)) (hκ : κ₀ ≤ κ)
    (hsmall : ∀ s ∈ Ici κ₀, ∀ y₀,
      |angularTemporal N i * incidentAmplitude N Λ lam y₀ *
        burgIntegral (angularDamping N Λ i) s| < 1)
    (r : WaveLattice) :
    let b := angularDamping N Λ i
    let v := incidentVelocity N Λ i
    let U := labels.incidentLineSolution i κ₀ φ lam f
    let q := incidentLineCoefficients labels i (incidentWave N Λ lam i) κ y φ
    (-(b : ℂ)⁻¹) * fderivWithin ℝ (fun x ↦ U x r) (profileDomain κ₀) (κ, y) (1, v) -
      U (κ, y) r + (κ : ℂ) ^ 2 * latticeAxialDerivative labels.d (latticeConv q (U (κ, y))) r =
      (labels.incidentResonances i).indicator (f (κ, y)) r := by
  intro b v U q
  let p := labels.primitiveGenerator i
  let M := labels.primitiveMultiplicity i
  let g := labels.incidentLineSource i f
  let F := lineForcing p M φ g
  have hp := labels.primitive_generator_angular_ne_zero i
  have hM := labels.primitive_multiplicity_pos i
  have hf' := labels.rapid_incidentLineSource i hf
  have hz : (κ, y) ∈ profileDomain κ₀ := ⟨hκ, mem_univ _⟩
  have hb : 0 < b :=
    (div_pos (pow_pos (Nat.cast_pos.mpr hΛ) 2) (by norm_num : (0 : ℝ) < 256)).trans_le
      (angular_damping_bounds hN Λ i).1
  have heq := labels.forced_burg_wave_projected_lattice_equation_within hN hΛ i hp hM
    (labels.eq_primitive_multiplicity_nsmul i) (φ := φ) (y := y) (F := F) hlam (contDiffOn_lineForcing (φ := φ) hf' hp hM)
    (fun s _ z ↦ periodic_lineForcing (z := (s, z)) hM) hκ hsmall r
  refine heq.trans ?_
  change (-(b : ℂ)⁻¹) * coveredLineCoefficients p M φ F (κ, y) r = _
  rw [covered_line_coefficients_lineForcing hf' hp hM hz
    (labels.conj_symmetric_incidentLineSource i (hreal _ hz))]
  by_cases hr : r ∈ range (fun k : ℤ ↦ k • p)
  · obtain ⟨k, rfl⟩ := hr
    rw [line_embedding_apply_zsmul hp]
    change (-(b : ℂ)⁻¹) * ((↑(-b) : ℂ) * _) = _
    rw [Complex.ofReal_neg, ← mul_assoc, neg_mul_neg,
      inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hb.ne'), one_mul]
  · have hnot : r ∉ labels.incidentResonances i := by
      intro hi
      obtain ⟨k, _, hk⟩ := (labels.mem_incident_resonances_iff i).mp hi
      exact hr ⟨k, hk.symm⟩
    rw [line_embedding_apply_of_not_mem_range _ hr, mul_zero, indicator_of_notMem hnot]

end IncidentLabels
end NLW
