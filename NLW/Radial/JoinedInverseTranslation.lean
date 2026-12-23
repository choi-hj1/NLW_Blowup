module

public import NLW.Radial.JoinedPhysicalComparisons
public import NLW.Radial.JoinedPhysicalNormComparison
public import NLW.Radial.PhysicalComparison

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Inverse-translation jets, measurability, and integrability for joined comparisons

Supplies the inverse-translation jet identities, measurability facts, and
integrability facts on the ball and shell strips consumed by
`NLW.Radial.JoinedPhysicalComparisons`, built from `PhysicalComparison` and
`JoinedPhysicalNormComparison`.
-/

public section

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace Interval Topology

namespace NLW

local notation "Tr" => OuterTorus × UnitSphere
local notation "area" R => (joinedAngularArea R • outerTransverseMeasure)
local notation "strip[" a ", " b ", " R "]" =>
  Measure.prod (shellIntervalMeasure a b) (joinedAngularArea R • outerTransverseMeasure)

local instance instSFiniteJoinedInverseTranslation (a b : ℝ) :
    SFinite (shellIntervalMeasure a b) := by
  change SFinite (volume.restrict (Ioc a b))
  infer_instance

private theorem ae_mem_Ioo_joinedInverseTranslation (a b R : ℝ) :
    ∀ᵐ z : ℝ × Tr ∂strip[a, b, R], z.1 ∈ Ioo a b := by
  change ∀ᵐ z : ℝ × Tr ∂((volume.restrict (Ioc a b)).prod (area R)), z.1 ∈ Ioo a b
  rw [← restrict_Ioo_eq_restrict_Ioc, Measure.restrict_prod_eq_prod_univ]
  exact (ae_restrict_mem (measurableSet_Ioo.prod MeasurableSet.univ)).mono
    fun _ hz => hz.1

private theorem integrable_joinedInverseTranslationStrip {a b R : ℝ}
    {E : Type*} [NormedAddCommGroup E] {g : ℝ × Tr → E}
    (hg : ContinuousOn g (Icc a b ×ˢ univ)) :
    Integrable g strip[a, b, R] := by
  let _instCompactJoinedInverseTranslation : CompactSpace UnitSphere :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space) 1)
  change Integrable g ((volume.restrict (Ioc a b)).prod (area R))
  rw [Measure.restrict_prod_eq_prod_univ]
  exact (hg.integrableOn_compact (isCompact_Icc.prod isCompact_univ)).mono_set
    (prod_mono Ioc_subset_Icc_self Subset.rfl)

private theorem aemeasurable_joinedInverseTranslationStrip {a b R : ℝ}
    {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    {g : ℝ × Tr → E} (hg : ContinuousOn g (Ioc a b ×ˢ univ)) :
    AEMeasurable g strip[a, b, R] := by
  change AEMeasurable g ((volume.restrict (Ioc a b)).prod (area R))
  rw [Measure.restrict_prod_eq_prod_univ]
  exact hg.aemeasurable (measurableSet_Ioc.prod MeasurableSet.univ)

private theorem continuousOn_joinedInverseTranslation_rho
    {ε rc : ℝ} {N : ℕ} {ψ ξ : ℝ → ℝ} (ystar : UnitSphere)
    (hψ : Continuous ψ) (hψ₀ : ∀ x, 0 ≤ ψ x) (hε : 0 ≤ ε)
    (hξ : ContinuousOn ξ (Ioc 0 rc)) :
    ContinuousOn (fun z : ℝ × Tr =>
      radialWeightRho
        (radialWeightCutoff (ε ^ (2 * N) * ‖(z.2.2 : Space) - ystar‖ ^ 2) ε ψ ξ) z.1)
      (Ioc 0 rc ×ˢ univ) := by
  have hξz : ContinuousOn (fun z : ℝ × Tr => ξ z.1) (Ioc 0 rc ×ˢ univ) :=
    hξ.comp (continuous_fst (X := ℝ) (Y := Tr)).continuousOn (fun _ hz => hz.1)
  have hp : ContinuousOn
      (fun z : ℝ × Tr => ε ^ (2 * N) * ‖(z.2.2 : Space) - ystar‖ ^ 2)
      (Ioc 0 rc ×ˢ univ) :=
    (continuous_const.mul
      (((continuous_subtypeVal.comp (continuous_snd.comp continuous_snd)).sub
        continuous_const).norm.pow 2)).continuousOn
  have hz : ContinuousOn
      (fun z : ℝ × Tr =>
        radialWeightCutoff (ε ^ (2 * N) * ‖(z.2.2 : Space) - ystar‖ ^ 2) ε ψ ξ z.1)
      (Ioc 0 rc ×ˢ univ) :=
    hp.mul ((hψ.comp_continuousOn hξz).mul
      (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hξz)))
  refine (continuousOn_const.add hz).inv₀ fun z _ => ne_of_gt ?_
  change 0 < 1 +
    radialWeightCutoff (ε ^ (2 * N) * ‖(z.2.2 : Space) - ystar‖ ^ 2) ε ψ ξ z.1
  have hcutoff : 0 ≤
      radialWeightCutoff (ε ^ (2 * N) * ‖(z.2.2 : Space) - ystar‖ ^ 2) ε ψ ξ z.1 := by
    unfold radialWeightCutoff
    exact mul_nonneg (mul_nonneg (pow_nonneg hε _) (sq_nonneg _))
      (mul_nonneg (hψ₀ (ξ z.1)) (Real.exp_nonneg _))
  linarith only [hcutoff]

section BallJets

/-- Section 5.2, (5.20) and Section 5.4, (5.40): inverse-translation jets for a conjugated ball
field family with the actual amplitude `radialConjugationAmplitude` and shift
`radialConjugationShift`. Supplies the `hfields` hypothesis of
`integral_joinedActual_ball_energy_le`. -/
theorem joinedActual_ball_inverse_translation_jets
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {α rc T R : ℝ} {v ξ : ℝ → ℝ}
    (f : Tr → BallFields E)
    {φ : Tr → ℝ × ℝ → ℝ} {L : Tr → ℝ → (ℝ × ℝ) →L[ℝ] ℝ}
    {g : Tr → ℝ → Space → ℝ}
    (hα : 0 ≤ α) (hrc : rc ∈ Ioo 0 T)
    (hξc : ContinuousOn ξ (Ioo 0 T)) (hξpos : MapsTo ξ (Ioo 0 T) (Ioi 0))
    (hξd : ∀ r ∈ Ioo 0 rc, HasDerivAt ξ (radialA α (v (ξ r))) r)
    (hvξ : ContinuousOn (v ∘ ξ) (Ioo 0 T))
    (hφ : ∀ r ∈ Ioo 0 rc, ∀ y : Tr,
      HasFDerivAt (φ y) (L y r)
        (-radialConjugationShift α rc (v ∘ ξ) r, ξ r))
    (hF : ∀ r ∈ Ioo 0 rc, ∀ y : Tr,
      (f y).F r 0 = radialConjugationAmplitude α rc ξ r *
        φ y (-radialConjugationShift α rc (v ∘ ξ) r, ξ r))
    (hU : ∀ r ∈ Ioo 0 rc, ∀ y : Tr,
      HasDerivAt (fun x =>
        radialConjugationAmplitude α rc ξ x *
          φ y (-radialConjugationShift α rc (v ∘ ξ) x, ξ x))
        ((f y).U r 0) r)
    (hV : ∀ r ∈ Ioo 0 rc, ∀ y : Tr,
      HasDerivAt (fun t =>
        radialConjugationAmplitude α rc ξ r *
          φ y (t - radialConjugationShift α rc (v ∘ ξ) r, ξ r))
        ((f y).V r 0) 0)
    (hg : ∀ r ∈ Ioo 0 rc, ∀ y : Tr, ContDiff ℝ ∞ (g y r))
    (hG : ∀ r ∈ Ioo 0 rc, ∀ y : Tr,
      ‖(f y).G r 0‖ = ‖outerRotationGradient 1
        (fun x => radialConjugationAmplitude α rc ξ r * g y r x) y.2‖) :
    let A := fun r => radialA α (v (ξ r))
    let β := localizedBallCoefficients α ξ A
    let d := radialConjugationAmplitude α rc ξ
    let H := radialConjugationShift α rc (v ∘ ξ)
    let fξ := fun z : ℝ × Tr => L z.2 z.1 (0, 1)
    let Df := fun z : ℝ × Tr => L z.2 z.1 (1, 0)
    let u := fun z : ℝ × Tr => φ z.2 (-H z.1, ξ z.1)
    let G := fun z : ℝ × Tr => ‖outerRotationGradient (Real.sinh (ξ z.1)) (g z.2 z.1) z.2.2‖
    ∀ᵐ z ∂strip[0, rc, R],
      (f z.2).U z.1 0 = d z.1 * (A z.1 * fξ z +
        (β.s - β.s ^ 2 * v (ξ z.1)) * Df z + (Real.coth (ξ z.1) - β.B) * u z) ∧
      (f z.2).V z.1 0 = d z.1 * Df z ∧
      (f z.2).F z.1 0 = d z.1 * u z ∧
      ‖(f z.2).G z.1 0‖ = |d z.1| * Real.sinh (ξ z.1) * G z := by
  intro A β d H fξ Df u G
  filter_upwards [ae_mem_Ioo_joinedInverseTranslation 0 rc R] with z hz
  have hsub : Ioo 0 rc ⊆ Ioo 0 T := Ioo_subset_Ioo_right hrc.2.le
  have hzT : z.1 ∈ Ioo 0 T := hsub hz
  have hd : HasDerivAt d (d z.1 * (Real.coth (ξ z.1) - β.B)) z.1 :=
    hasDerivAt_radialConjugationAmplitude hξc hξpos hrc hzT
  have hsq : β.s ^ 2 = 1 + 2 * α := Real.sq_sqrt (by linarith only [hα])
  have hH : HasDerivAt H (β.s ^ 2 * v (ξ z.1) - β.s) z.1 := by
    have h := hasDerivAt_radialConjugationShift (α := α) hvξ hrc hzT
    convert h using 1
    dsimp only [radialConjugationShiftRate]
    rw [hsq]
    rfl
  have hφz : HasFDerivAt (φ z.2) (L z.2 z.1) (0 - H z.1, ξ z.1) := by
    simpa only [zero_sub] using hφ z.1 hz z.2
  obtain ⟨hrad, htime⟩ := ball_conjugated_scalar_jets hφz hd hH (hξd z.1 hz)
  have hUeq : (f z.2).U z.1 0 =
      d z.1 * (A z.1 * fξ z + (β.s - β.s ^ 2 * v (ξ z.1)) * Df z +
        (Real.coth (ξ z.1) - β.B) * u z) := by
    have hh := (hU z.1 hz z.2).unique (by
      simpa only [zero_sub] using hrad)
    simpa only [zero_sub, fξ, Df, u] using hh
  have hVeq : (f z.2).V z.1 0 = d z.1 * Df z :=
    (hV z.1 hz z.2).unique htime
  have hFeq : (f z.2).F z.1 0 = d z.1 * u z := hF z.1 hz z.2
  have hGeq : ‖(f z.2).G z.1 0‖ = |d z.1| * Real.sinh (ξ z.1) * G z := by
    rw [hG z.1 hz z.2]
    exact norm_ball_angular_gradient_conjugated (hg z.1 hz z.2) z.2.2 (d z.1) (hξpos hzT)
  exact ⟨hUeq, hVeq, hFeq, hGeq⟩

/-- Section 5.4, (5.40): projection of `joinedActual_ball_inverse_translation_jets` dropping the
angular gradient identity, matching the `hfields` hypothesis of
`abs_integral_joinedActual_physical_ball_load_le`. -/
theorem joinedActual_ball_load_field_jets
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {α rc T R : ℝ} {v ξ : ℝ → ℝ}
    (f : Tr → BallFields E)
    {φ : Tr → ℝ × ℝ → ℝ} {L : Tr → ℝ → (ℝ × ℝ) →L[ℝ] ℝ}
    {g : Tr → ℝ → Space → ℝ}
    (hα : 0 ≤ α) (hrc : rc ∈ Ioo 0 T)
    (hξc : ContinuousOn ξ (Ioo 0 T)) (hξpos : MapsTo ξ (Ioo 0 T) (Ioi 0))
    (hξd : ∀ r ∈ Ioo 0 rc, HasDerivAt ξ (radialA α (v (ξ r))) r)
    (hvξ : ContinuousOn (v ∘ ξ) (Ioo 0 T))
    (hφ : ∀ r ∈ Ioo 0 rc, ∀ y : Tr,
      HasFDerivAt (φ y) (L y r)
        (-radialConjugationShift α rc (v ∘ ξ) r, ξ r))
    (hF : ∀ r ∈ Ioo 0 rc, ∀ y : Tr,
      (f y).F r 0 = radialConjugationAmplitude α rc ξ r *
        φ y (-radialConjugationShift α rc (v ∘ ξ) r, ξ r))
    (hU : ∀ r ∈ Ioo 0 rc, ∀ y : Tr,
      HasDerivAt (fun x =>
        radialConjugationAmplitude α rc ξ x *
          φ y (-radialConjugationShift α rc (v ∘ ξ) x, ξ x))
        ((f y).U r 0) r)
    (hV : ∀ r ∈ Ioo 0 rc, ∀ y : Tr,
      HasDerivAt (fun t =>
        radialConjugationAmplitude α rc ξ r *
          φ y (t - radialConjugationShift α rc (v ∘ ξ) r, ξ r))
        ((f y).V r 0) 0)
    (hg : ∀ r ∈ Ioo 0 rc, ∀ y : Tr, ContDiff ℝ ∞ (g y r))
    (hG : ∀ r ∈ Ioo 0 rc, ∀ y : Tr,
      ‖(f y).G r 0‖ = ‖outerRotationGradient 1
        (fun x => radialConjugationAmplitude α rc ξ r * g y r x) y.2‖) :
    let A := fun r => radialA α (v (ξ r))
    let β := localizedBallCoefficients α ξ A
    let d := radialConjugationAmplitude α rc ξ
    let H := radialConjugationShift α rc (v ∘ ξ)
    let fξ := fun z : ℝ × Tr => L z.2 z.1 (0, 1)
    let Df := fun z : ℝ × Tr => L z.2 z.1 (1, 0)
    let u := fun z : ℝ × Tr => φ z.2 (-H z.1, ξ z.1)
    ∀ᵐ z ∂strip[0, rc, R],
      (f z.2).U z.1 0 = d z.1 * (A z.1 * fξ z +
        (β.s - β.s ^ 2 * v (ξ z.1)) * Df z + (Real.coth (ξ z.1) - β.B) * u z) ∧
      (f z.2).V z.1 0 = d z.1 * Df z ∧
      (f z.2).F z.1 0 = d z.1 * u z :=
  (joinedActual_ball_inverse_translation_jets (R := R) f hα hrc hξc hξpos hξd hvξ hφ hF hU hV hg hG).mono
    fun _ hz => ⟨hz.1, hz.2.1, hz.2.2.1⟩

end BallJets

section BallMeasurability

/-- Section 5.2, (5.20): measurability of the radial derivative energy density and the center Hardy
density on the ball strip, matching `hDm` and `hHm` of `integral_joinedActual_ball_energy_le`. -/
theorem joinedActual_ball_center_measurability
    {E : Type*} {rc R δ : ℝ}
    (f : Tr → BallFields E) (p : Tr → BallWeights E)
    (hw : ContinuousOn (fun z : ℝ × Tr => (p z.2).w z.1) (Ioc 0 rc ×ˢ univ))
    (hU : ContinuousOn (fun z : ℝ × Tr => (f z.2).U z.1 0) (Ioc 0 rc ×ˢ univ))
    (hF : ContinuousOn (fun z : ℝ × Tr => (f z.2).F z.1 0) (Ioc 0 rc ×ˢ univ)) :
    let ν := strip[0, rc, R]
    AEMeasurable (fun z => (p z.2).w z.1 * (f z.2).U z.1 0 ^ 2) ν ∧
    AEMeasurable (fun z => ballCenterHardyDensity δ z.1 ((p z.2).w z.1)
      ((f z.2).F z.1 0)) ν := by
  intro ν
  have hDm : AEMeasurable (fun z => (p z.2).w z.1 * (f z.2).U z.1 0 ^ 2) ν :=
    aemeasurable_joinedInverseTranslationStrip (hw.mul (hU.pow 2))
  have hquot : AEMeasurable (fun z : ℝ × Tr =>
      (p z.2).w z.1 * ((f z.2).F z.1 0 / z.1) ^ 2) ν :=
    aemeasurable_joinedInverseTranslationStrip
      (hw.mul ((hF.div continuous_fst.continuousOn (fun _ hz => hz.1.1.ne')).pow 2))
  have hHm : AEMeasurable (fun z => ballCenterHardyDensity δ z.1 ((p z.2).w z.1)
      ((f z.2).F z.1 0)) ν := by
    have he : (fun z : ℝ × Tr =>
        ballCenterHardyDensity δ z.1 ((p z.2).w z.1) ((f z.2).F z.1 0)) =
      (Prod.fst ⁻¹' Iic δ).indicator (fun z : ℝ × Tr =>
        (p z.2).w z.1 * ((f z.2).F z.1 0 / z.1) ^ 2) := by
      funext z
      simp only [ballCenterHardyDensity, indicator, mem_preimage, mem_Iic]
    rw [he]
    exact hquot.indicator (measurable_fst measurableSet_Iic)
  exact ⟨hDm, hHm⟩

/-- Section 5.4, (5.40): measurability of the physical ball density, amplitude, clock Jacobian,
multiplier, and source on the ball strip, matching the `AEMeasurable` hypotheses of
`abs_integral_joinedActual_physical_ball_load_le`. -/
theorem joinedActual_ball_load_measurability
    {ε α rc R : ℝ} {N : ℕ} {ψ ξ v : ℝ → ℝ} (ystar : UnitSphere)
    {m source : ℝ × Tr → ℝ}
    (he : 0 ≤ ε) (hψ : Continuous ψ) (hψ₀ : ∀ x, 0 ≤ ψ x)
    (hξ : ContinuousOn ξ (Ioc 0 rc))
    (hA : ContinuousOn (fun r => radialA α (v (ξ r))) (Ioc 0 rc))
    (hd : ContinuousOn (radialConjugationAmplitude α rc ξ) (Ioc 0 rc))
    (hm : ContinuousOn m (Ioc 0 rc ×ˢ univ))
    (hsource : AEMeasurable source strip[0, rc, R]) :
    let ν := strip[0, rc, R]
    let A := fun r => radialA α (v (ξ r))
    let d := radialConjugationAmplitude α rc ξ
    let ρ := fun (r : ℝ) (y : UnitSphere) => radialWeightRho
      (radialWeightCutoff (ε ^ (2 * N) * ‖(y : Space) - ystar‖ ^ 2) ε ψ ξ) r
    let density := fun z : ℝ × Tr => ballPhysicalDensity R (ρ z.1 z.2.2) (ξ z.1) (A z.1)
    AEMeasurable density ν ∧
    AEMeasurable (d ∘ Prod.fst) ν ∧
    AEMeasurable (A ∘ Prod.fst) ν ∧
    AEMeasurable m ν ∧
    AEMeasurable source ν := by
  intro ν A d ρ density
  have hρc : ContinuousOn (fun z : ℝ × Tr => ρ z.1 z.2.2) (Ioc 0 rc ×ˢ univ) :=
    continuousOn_joinedInverseTranslation_rho ystar hψ hψ₀ he hξ
  have hξz : ContinuousOn (fun z : ℝ × Tr => ξ z.1) (Ioc 0 rc ×ˢ univ) :=
    hξ.comp (continuous_fst (X := ℝ) (Y := Tr)).continuousOn (fun _ hz => hz.1)
  have hAz : ContinuousOn (A ∘ Prod.fst) (Ioc 0 rc ×ˢ univ) :=
    hA.comp (continuous_fst (X := ℝ) (Y := Tr)).continuousOn (fun _ hz => hz.1)
  have hdz : ContinuousOn (d ∘ Prod.fst) (Ioc 0 rc ×ˢ univ) :=
    hd.comp (continuous_fst (X := ℝ) (Y := Tr)).continuousOn (fun _ hz => hz.1)
  have hDensity : ContinuousOn density (Ioc 0 rc ×ˢ univ) :=
    ((hρc.mul ((Real.continuous_sinh.comp_continuousOn hξz).pow 2)).mul hAz).div_const (R ^ 2)
  exact ⟨aemeasurable_joinedInverseTranslationStrip hDensity,
    aemeasurable_joinedInverseTranslationStrip hdz,
    aemeasurable_joinedInverseTranslationStrip hAz,
    aemeasurable_joinedInverseTranslationStrip hm,
    hsource⟩

/-- Section 5.2, (5.20): integrability of the physical ball energy and bulk multiplier density on
the ball strip, from continuity of the energy and the axis-jet bounds of `PhysicalJoinedCore`. -/
theorem joinedActual_ball_energy_and_bulk_integrable
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ε α δ rc R m N₀ M : ℝ} {N : ℕ} {ψ ξ v : ℝ → ℝ} (ystar : UnitSphere)
    (f : Tr → BallFields E) (p : Tr → BallWeights E)
    {fξ Df u G : ℝ × Tr → ℝ}
    (he : 0 ≤ ε) (hψ : Continuous ψ) (hψ₀ : ∀ x, 0 ≤ ψ x)
    (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hδc : δ ≤ rc) (hm : 0 < m) (hM : 0 ≤ M)
    (hξ : ContinuousOn ξ (Icc 0 rc))
    (hA : ContinuousOn (fun r => radialA α (v (ξ r))) (Icc 0 rc))
    (hclock : ∀ r ∈ Ioc 0 δ, m * r ≤ ξ r)
    (hAb : ∀ r ∈ Ioc 0 δ, ‖radialA α (v (ξ r))‖ ≤ N₀)
    (hF : ∀ r ∈ Ioc 0 δ, ∀ y, ‖(f y).F r 0‖ ≤ M * r)
    (hV : ∀ r ∈ Ioc 0 δ, ∀ y, ‖(f y).V r 0‖ ≤ M * r)
    (hG : ∀ r ∈ Ioc 0 δ, ∀ y, ‖(f y).G r 0‖ ≤ M * r)
    (hL : ∀ r ∈ Ioc 0 δ, ∀ y, ‖(f y).lap r 0‖ ≤ M * r)
    (hU : ∀ r ∈ Ioc 0 δ, ∀ y, ‖(f y).U r 0‖ ≤ M)
    (hUr : ∀ r ∈ Ioc 0 δ, ∀ y, ‖deriv (fun x => (f y).U x 0) r‖ ≤ M)
    (hUt : ∀ r ∈ Ioc 0 δ, ∀ y, ‖deriv ((f y).U r) 0‖ ≤ M)
    (hw : ∀ r ∈ Ioc 0 δ, ∀ y, ‖(p y).w r‖ ≤ M)
    (hdw : ∀ r ∈ Ioc 0 δ, ∀ y, ‖deriv (p y).w r‖ ≤ M)
    (hddw : ∀ r ∈ Ioc 0 δ, ∀ y, ‖deriv (deriv (p y).w) r‖ ≤ M)
    (ha : ∀ r ∈ Ioc 0 δ, ∀ y, (p y).a =ᶠ[𝓝 r] fun _ => 0)
    (hGa : ∀ r ∈ Ioc 0 δ, ∀ y, (p y).Ga r = 0)
    (hGw : ∀ r ∈ Ioc 0 δ, ∀ y, (p y).Gw r = 0)
    (hfξc : ContinuousOn fξ (Icc 0 rc ×ˢ univ))
    (hDfc : ContinuousOn Df (Icc 0 rc ×ˢ univ))
    (huc : ContinuousOn u (Icc 0 rc ×ˢ univ))
    (hGc : ContinuousOn G (Icc 0 rc ×ˢ univ))
    (hpairC : ContinuousOn (fun z : ℝ × Tr =>
      (localizedBallCoefficients α ξ (fun r => radialA α (v (ξ r)))).multiplierPairing
        (f z.2) (p z.2) z.1 0) (Ioc 0 rc ×ˢ univ))
    (hbulkC : ContinuousOn (fun z : ℝ × Tr =>
      (localizedBallCoefficients α ξ (fun r => radialA α (v (ξ r)))).multiplierBulk
        (f z.2) (p z.2) z.1 0) (Ioc 0 rc ×ˢ univ)) :
    let ν := strip[0, rc, R]
    let A := fun r => radialA α (v (ξ r))
    let β := localizedBallCoefficients α ξ A
    let ρ := fun (r : ℝ) (y : UnitSphere) => radialWeightRho
      (radialWeightCutoff (ε ^ (2 * N) * ‖(y : Space) - ystar‖ ^ 2) ε ψ ξ) r
    let density := fun z : ℝ × Tr => ballPhysicalDensity R (ρ z.1 z.2.2) (ξ z.1) (A z.1)
    let energy := fun z => density z * (fξ z ^ 2 + Df z ^ 2 + u z ^ 2 + G z ^ 2)
    let bulk := fun r y => β.multiplierBulk (f y) (p y) r 0
    Integrable energy ν ∧ Integrable (Function.uncurry bulk) ν := by
  intro ν A β ρ density energy bulk
  have hρc : ContinuousOn (fun z : ℝ × Tr => ρ z.1 z.2.2) (Icc 0 rc ×ˢ univ) := by
    have hξz : ContinuousOn (fun z : ℝ × Tr => ξ z.1) (Icc 0 rc ×ˢ univ) :=
      hξ.comp (continuous_fst (X := ℝ) (Y := Tr)).continuousOn (fun _ hz => hz.1)
    have hp : ContinuousOn
        (fun z : ℝ × Tr => ε ^ (2 * N) * ‖(z.2.2 : Space) - ystar‖ ^ 2)
        (Icc 0 rc ×ˢ univ) :=
      (continuous_const.mul
        (((continuous_subtypeVal.comp (continuous_snd.comp continuous_snd)).sub
          continuous_const).norm.pow 2)).continuousOn
    have hz : ContinuousOn
        (fun z : ℝ × Tr =>
          radialWeightCutoff (ε ^ (2 * N) * ‖(z.2.2 : Space) - ystar‖ ^ 2) ε ψ ξ z.1)
        (Icc 0 rc ×ˢ univ) :=
      hp.mul ((hψ.comp_continuousOn hξz).mul
        (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hξz)))
    refine (continuousOn_const.add hz).inv₀ fun z _ => ne_of_gt ?_
    change 0 < 1 +
      radialWeightCutoff (ε ^ (2 * N) * ‖(z.2.2 : Space) - ystar‖ ^ 2) ε ψ ξ z.1
    have hcutoff : 0 ≤
        radialWeightCutoff (ε ^ (2 * N) * ‖(z.2.2 : Space) - ystar‖ ^ 2) ε ψ ξ z.1 := by
      unfold radialWeightCutoff
      exact mul_nonneg (mul_nonneg (pow_nonneg he _) (sq_nonneg _))
        (mul_nonneg (hψ₀ (ξ z.1)) (Real.exp_nonneg _))
    linarith only [hcutoff]
  have hξz : ContinuousOn (fun z : ℝ × Tr => ξ z.1) (Icc 0 rc ×ˢ univ) :=
    hξ.comp (continuous_fst (X := ℝ) (Y := Tr)).continuousOn (fun _ hz => hz.1)
  have hAz : ContinuousOn (fun z : ℝ × Tr => A z.1) (Icc 0 rc ×ˢ univ) :=
    hA.comp (continuous_fst (X := ℝ) (Y := Tr)).continuousOn (fun _ hz => hz.1)
  have hDensity : ContinuousOn density (Icc 0 rc ×ˢ univ) :=
    ((hρc.mul ((Real.continuous_sinh.comp_continuousOn hξz).pow 2)).mul hAz).div_const (R ^ 2)
  have henergy : Integrable energy ν :=
    integrable_joinedInverseTranslationStrip
      (hDensity.mul ((((hfξc.pow 2).add (hDfc.pow 2)).add (huc.pow 2)).add (hGc.pow 2)))
  let _instCompactJoinedInvBulk : CompactSpace UnitSphere :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space) 1)
  let _instProbJoinedInvBulk : IsProbabilityMeasure outerTransverseMeasure := by
    change IsProbabilityMeasure (outerTorusMeasure.prod sphereProb)
    infer_instance
  have hbulkBase : Integrable (Function.uncurry bulk)
      ((volume.restrict (Ioc 0 rc)).prod outerTransverseMeasure) :=
    (integrable_localizedBall_pairing_and_bulk_of_axis_jets
      (μ := outerTransverseMeasure) f p hδ hδ₁ hδc hm hM
      hclock hAb hF hV hG hL hU hUr hUt hw hdw hddw ha hGa hGw hpairC hbulkC).2
  refine ⟨henergy, ?_⟩
  change Integrable (Function.uncurry bulk)
    ((volume.restrict (Ioc 0 rc)).prod (joinedAngularArea R • outerTransverseMeasure))
  rw [Measure.prod_smul_right]
  exact hbulkBase.smul_measure ENNReal.coe_ne_top

/-- Section 5.2, (5.20) and Section 5.4, (5.40): measurability, integrability, and exact physical
forcing norm identity for a finite modal ball source under `joinedBallForcingWeight`. -/
theorem joinedActual_ball_modal_source_integrable {ι : Type*} (s : Finset ι)
    {ε α rc R S : ℝ} {N : ℕ} {ψ v ξ q : ℝ → ℝ} {Ω : ℝ × ℝ}
    {m : ι → ℤ × ℤ} {l : ι → ℕ} {Y : ι → Space → ℝ} {h : ι → ℝ → ℂ}
    (ystar : UnitSphere)
    (hε : ε ≠ 0) (hrc : 0 < rc) (hR : 0 < R) (hS : S ≠ 0)
    (hψ : Continuous ψ) (hψ₀ : ∀ x, 0 ≤ ψ x)
    (hξ : ContinuousOn ξ (Icc 0 rc)) (hξ₀ : ξ 0 = 0) (hξc : ξ rc = R)
    (hmap : MapsTo ξ (Icc 0 rc) (Icc 0 R))
    (hpos : ∀ r ∈ Ioc 0 rc, 0 < ξ r)
    (hvξ : Continuous (v ∘ ξ))
    (hA : Continuous (fun x => radialA α (v x)))
    (hA₀ : ∀ r ∈ Ioo 0 rc, radialA α (v (ξ r)) ≠ 0)
    (hclock : ∀ r ∈ Ioc 0 rc, HasDerivAt ξ (radialA α (v (ξ r))) r)
    (hq : ∀ r ∈ Ioc 0 rc, q r =
      (1 - radialA α (v (ξ r))) * Real.coth (ξ r) +
        radialA α (v (ξ r)) - radialConjugationB α)
    (hY : ∀ i ∈ s, Continuous (Y i)) (hh : ∀ i ∈ s, ContinuousOn (h i) (Icc 0 R)) :
    let A := fun x => radialA α (v x)
    let physical := joinedModalTrace s m Y (fun i x => (A x : ℂ) * (x : ℂ) ^ l i * h i x)
    let source := fun z : ℝ × Tr =>
      joinedModalTrace s m Y (fun i r =>
        normalizedBallModeFactor α (matchedBallFrequency (m i) Ω ε) rc v ξ r *
          ((A (ξ r) : ℂ) ^ 2 * (ξ r : ℂ) ^ l i * h i (ξ r))) z.1 z.2.1 z.2.2 /
          (joinedRegularAmplitude rc ξ q z.1 * A (ξ z.1))
    let ρ := fun (r : ℝ) (y : UnitSphere) => radialWeightRho
      (radialWeightCutoff (ε ^ (2 * N) * ‖(y : Space) - ystar‖ ^ 2) ε ψ ξ) r
    let density := fun z : ℝ × Tr => ballPhysicalDensity S (ρ z.1 z.2.2) (ξ z.1) (A (ξ z.1))
    let ρb := joinedBallForcingWeight ε R N ψ hψ hψ₀ ystar
    AEMeasurable source strip[0, rc, S] ∧
    Integrable (fun z => density z * source z ^ 2) strip[0, rc, S] ∧
    (∫ z, density z * source z ^ 2 ∂strip[0, rc, S]) =
      ∫ z, physical z.1.1 z.1.2 z.2 ^ 2 ∂ballForcingMeasure R ρb := by
  intro A physical source ρ density ρb
  let w : ℝ × UnitSphere → ℝ := fun z =>
    radialWeightRho
      (radialWeightCutoff (ε ^ (2 * N) * ‖(z.2 : Space) - ystar‖ ^ 2) ε ψ id) z.1
  have hwc : ContinuousOn w (Icc 0 R ×ˢ univ) := by
    have hp : ContinuousOn
        (fun z : ℝ × UnitSphere => ε ^ (2 * N) * ‖(z.2 : Space) - ystar‖ ^ 2)
        (Icc 0 R ×ˢ univ) :=
      (continuous_const.mul
        (((continuous_subtypeVal.comp continuous_snd).sub continuous_const).norm.pow 2)).continuousOn
    have hz : ContinuousOn
        (fun z : ℝ × UnitSphere =>
          radialWeightCutoff (ε ^ (2 * N) * ‖(z.2 : Space) - ystar‖ ^ 2) ε ψ id z.1)
        (Icc 0 R ×ˢ univ) :=
      hp.mul ((hψ.comp_continuousOn continuous_fst.continuousOn).mul
        (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul continuous_fst.continuousOn)))
    exact (continuousOn_const.add hz).inv₀ fun z _ => by
      change 1 + ε ^ (2 * N) * ‖(z.2 : Space) - ystar‖ ^ 2 *
        (ψ z.1 * Real.exp ((2 - 2 * ε ^ 3) * z.1)) ≠ 0
      apply ne_of_gt
      have : 0 ≤ ε ^ (2 * N) := by rw [Nat.mul_comm, pow_mul]; exact sq_nonneg _
      have := mul_nonneg (mul_nonneg this (sq_nonneg ‖(z.2 : Space) - ystar‖))
        (mul_nonneg (hψ₀ z.1) (Real.exp_nonneg ((2 - 2 * ε ^ 3) * z.1)))
      linarith only [this]
  have hρw : ∀ z : BallForcingDomain R, ρb z = w (z.1.1, z.2) := fun z =>
    joinedBallForcingWeight_clock_apply (ξ := id) hψ hψ₀ ystar z.2 z.1.2 z.1.1 z.1.1.property
  have hρb_nonneg : ∀ z : BallForcingDomain R, 0 ≤ ρb z := fun z => by
    rw [hρw z]
    dsimp only [w, radialWeightRho, radialWeightCutoff, id_eq]
    apply inv_nonneg.mpr
    have : 0 ≤ ε ^ (2 * N) := by rw [Nat.mul_comm, pow_mul]; exact sq_nonneg _
    have := mul_nonneg (mul_nonneg this (sq_nonneg ‖(z.2 : Space) - ystar‖))
      (mul_nonneg (hψ₀ z.1.1) (Real.exp_nonneg ((2 - 2 * ε ^ 3) * z.1.1)))
    linarith only [this]
  exact integral_joined_ball_modal_source s hε hrc hR hS hξ hξ₀ hξc hmap hpos
    hvξ hA hA₀ hclock hq hY hh w hwc ρb hρb_nonneg hρw

end BallMeasurability

section ShellContinuity

/-- Section 5.4, (5.40): continuity of the four physical shell energy slots for a finite modal sum,
matching the `ContinuousOn` premises of `joinedActual_shell_hbase_of_physical_pairing` and
`exists_joinedActual_shell_weighted_slot`. -/
theorem joinedActual_shell_energy_slots_continuousOn {ι : Type*} (s : Finset ι)
    {a b R : ℝ} {m : ι → ℤ × ℤ} {Ω : ℝ × ℝ} {Y : ι → Space → ℝ}
    {X U V : ι → ℝ → ℂ}
    (hY : ∀ i ∈ s, ContDiff ℝ ∞ (Y i))
    (hX : ∀ i ∈ s, ContinuousOn (X i) (Icc a b))
    (hU : ∀ i ∈ s, ContinuousOn (U i) (Icc a b))
    (hV : ∀ i ∈ s, ContinuousOn (V i) (Icc a b)) :
    let j := fun z : Tr => outerOrbitFields R Ω
      (joinedModalTrace s m Y X) (joinedModalTrace s m Y U) (joinedModalTrace s m Y V) z.1 z.2
    ContinuousOn (fun z : ℝ × Tr => (j z.2).F z.1 0) (Icc a b ×ˢ univ) ∧
    ContinuousOn (fun z : ℝ × Tr => (j z.2).U z.1 0) (Icc a b ×ˢ univ) ∧
    ContinuousOn (fun z : ℝ × Tr => (j z.2).V z.1 0) (Icc a b ×ˢ univ) ∧
    ContinuousOn (fun z : ℝ × Tr => (j z.2).G z.1 0) (Icc a b ×ˢ univ) :=
  continuousOn_joined_shell_energy_slots s hY hX hU hV

/-- Section 5.4, (5.40): continuity, weighted strip integrability, and exact physical forcing norm
identity for a finite modal shell operator image with `joinedShellForcingWeight`. -/
theorem joinedActual_shell_operator_continuousOn_and_integrable {ι E : Type*} (s : Finset ι)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ε a R S : ℝ} {N : ℕ} {c : OuterCoefficients} {Ω : ℝ × ℝ}
    {m : ι → ℤ × ℤ} {Y : ι → Space → ℝ} {g : ι → ℝ → ℂ}
    (ystar : UnitSphere) (j : Tr → OuterFields E)
    (he : ∀ x ∈ Icc a c.xc, ∀ z : Tr, c.operator (j z) x 0 =
      ∑ i ∈ s, matchedTorusPair (m i) (z.1 + outerPhaseShift Ω 0) (Y i z.2) (g i x))
    (hY : ∀ i ∈ s, Continuous (Y i)) (hg : ∀ i ∈ s, ContinuousOn (g i) (Icc a c.xc)) :
    let ρx := joinedShellForcingWeight ε S N ystar
    let x : ℝ × Tr → ℝ := fun z => c.operator (j z.2) z.1 0
    ContinuousOn x (Icc a c.xc ×ˢ univ) ∧
    Integrable (fun z => ρx z.2.2 * x z ^ 2) strip[a, c.xc, R] ∧
    (∫ z, ρx z.2.2 * x z ^ 2 ∂strip[a, c.xc, R]) =
      ∫ z, joinedModalTrace s m Y g z.1.1 z.1.2 z.2 ^ 2 ∂shellForcingMeasure a c.xc R ρx := by
  intro ρx x
  have hρx : ∀ y : UnitSphere, 0 ≤ ρx y := fun y =>
    inv_nonneg.mpr (by
      change 0 ≤ 1 + (ε ^ N * Real.exp ((1 - ε ^ 3) * S)) ^ 2 * ‖(y : Space) - ystar‖ ^ 2
      have := mul_nonneg (sq_nonneg (ε ^ N * Real.exp ((1 - ε ^ 3) * S)))
        (sq_nonneg ‖(y : Space) - ystar‖)
      linarith only [this])
  obtain ⟨hcont, heq⟩ := joined_shell_operator_source_comparison (R := R) s j he hY hg ρx hρx
  have hρc : ContinuousOn (fun z : ℝ × Tr => ρx z.2.2) (Icc a c.xc ×ˢ univ) :=
    (ρx.continuous.comp (continuous_snd.comp continuous_snd)).continuousOn
  exact ⟨hcont, integrable_joinedInverseTranslationStrip (hρc.mul (hcont.pow 2)), heq⟩

end ShellContinuity

end NLW
