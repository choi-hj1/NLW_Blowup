module

public import NLW.Radial.JoinedPhysicalInverse
public import NLW.Radial.ShellForcingDensity

import all NLW.Radial.BallForcingDensity
import all NLW.Radial.ShellForcingDensity
import all NLW.Radial.JoinedEnergyInverse
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Physical source and energy norms for the joined modal fields -/

public section

open Function MeasureTheory Set
open scoped ContDiff ENNReal Interval NNReal

namespace NLW

local notation "Transverse" => OuterTorus × UnitSphere

/-- The ball forcing measure is the explicit polar product measure with
hyperbolic radial Jacobian and unnormalized angular area. -/
theorem ballForcingMeasure_eq_withDensity (R : ℝ) (ρ : C(BallForcingDomain R, ℝ)) :
    ballForcingMeasure R ρ =
      ((((volume : Measure ℝ).comap (Subtype.val : Icc 0 R → ℝ)).prod
        outerTorusMeasure).prod sphereProb).withDensity
          (fun z => (volume : Measure Space).toSphere univ *
            ENNReal.ofReal (ρ z * Real.sinh z.1.1 ^ 2)) := by
  unfold ballForcingMeasure ballPolarBaseMeasure
  rfl

private theorem joined_strip_measure_preserving (a b : ℝ) :
    MeasurePreserving (fun z : ShellForcingDomain a b => ((z.1.1 : ℝ), z.1.2, z.2))
      ((((volume : Measure ℝ).comap (Subtype.val : Icc a b → ℝ)).prod
        outerTorusMeasure).prod sphereProb)
      ((volume.restrict (Ioc a b)).prod outerTransverseMeasure) := by
  rw [restrict_Ioc_eq_restrict_Icc]
  exact ((measurePreserving_subtypeVal measurableSet_Icc).prod
    (MeasurePreserving.id outerTransverseMeasure)).comp
    (measurePreserving_prodAssoc _ _ _)

private theorem joined_strip_embedding (a b : ℝ) :
    MeasurableEmbedding (fun z : ShellForcingDomain a b => ((z.1.1 : ℝ), z.1.2, z.2)) :=
  ((MeasurableEmbedding.subtypeVal measurableSet_Icc).prodMap MeasurableEmbedding.id).comp
    MeasurableEquiv.prodAssoc.measurableEmbedding

private theorem joined_compact_strip_integrable (area : ℝ≥0) {a b : ℝ}
    {f : ℝ × Transverse → ℝ} (hf : ContinuousOn f (Icc a b ×ˢ univ)) :
    Integrable f ((volume.restrict (Ioc a b)).prod (area • outerTransverseMeasure)) := by
  let _ : CompactSpace UnitSphere :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space) 1)
  rw [Measure.restrict_prod_eq_prod_univ]
  exact (hf.integrableOn_compact (isCompact_Icc.prod isCompact_univ)).mono_set
    (prod_mono Ioc_subset_Icc_self Subset.rfl)

private theorem joined_strip_ae_mem (a b : ℝ) (area : ℝ≥0) :
    ∀ᵐ z ∂((volume.restrict (Ioc a b)).prod (area • outerTransverseMeasure)),
      z.1 ∈ Ioc a b := by
  rw [Measure.restrict_prod_eq_prod_univ]
  exact (ae_restrict_mem (measurableSet_Ioc.prod MeasurableSet.univ)).mono fun _ hz => hz.1

private theorem integral_joined_strip_shift (a b : ℝ) (area : ℝ≥0)
    {f : ℝ × Transverse → ℝ} {shift : ℝ → OuterTorus}
    (hf : ContinuousOn f (Icc a b ×ˢ univ)) (hs : ContinuousOn shift (Icc a b)) :
    let μ := (volume.restrict (Ioc a b)).prod (area • outerTransverseMeasure)
    (∫ z, f (z.1, z.2.1 + shift z.1, z.2.2) ∂μ) = ∫ z, f z ∂μ := by
  intro μ
  let k := fun z : ℝ × Transverse => (z.1, z.2.1 + shift z.1, z.2.2)
  have hk : ContinuousOn k (Icc a b ×ˢ univ) :=
    continuous_fst.continuousOn.prodMk
      (((continuous_fst.comp continuous_snd).continuousOn.add
        (hs.comp continuous_fst.continuousOn
          (fun _ (hz : _ ∈ Icc a b ×ˢ univ) => hz.1))).prodMk
        (continuous_snd.comp continuous_snd).continuousOn)
  have hi := joined_compact_strip_integrable area (hf.comp hk fun _ hz => ⟨hz.1, mem_univ _⟩)
  change (∫ z, (f ∘ k) z ∂μ) = _
  rw [integral_prod _ hi, integral_prod _ (joined_compact_strip_integrable area hf)]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := a) (b := b))]
    with r hr
  have htr : MeasurePreserving (fun z : Transverse => (z.1 + shift r, z.2))
      outerTransverseMeasure outerTransverseMeasure :=
    ((measurePreserving_add_right (volume : Measure UnitAddCircle) (shift r).1).prod
      (measurePreserving_add_right (volume : Measure UnitAddCircle) (shift r).2)).prod
      (MeasurePreserving.id sphereProb)
  have he : MeasurableEmbedding (fun z : Transverse => (z.1 + shift r, z.2)) :=
    (MeasurableEquiv.addRight (shift r)).measurableEmbedding.prodMap MeasurableEmbedding.id
  change (∫ z : Transverse, f (r, z.1 + shift r, z.2) ∂(area • outerTransverseMeasure)) = _
  simp only [integral_smul_nnreal_measure]
  rw [htr.integral_comp he (fun z => f (r, z))]


/-- Simultaneous change of the radial clock and translation of the phase
in an integral against the transverse measure. -/
theorem integral_joined_clock_phase_change {rc R : ℝ} {ξ A : ℝ → ℝ}
    {shift : ℝ → OuterTorus} {f : ℝ × Transverse → ℝ}
    (hrc : 0 ≤ rc) (hR : 0 ≤ R) (area : ℝ≥0)
    (hξ : ContinuousOn ξ (Icc 0 rc)) (hA : ContinuousOn A (Icc 0 rc))
    (hmap : MapsTo ξ (Icc 0 rc) (Icc 0 R))
    (hξ₀ : ξ 0 = 0) (hξc : ξ rc = R)
    (hclock : ∀ r ∈ Ioo 0 rc, HasDerivAt ξ (A r) r)
    (hs : ContinuousOn shift (Icc 0 rc)) (hf : ContinuousOn f (Icc 0 R ×ˢ univ)) :
    (∫ z, A z.1 * f (ξ z.1, z.2.1 + shift z.1, z.2.2)
      ∂((volume.restrict (Ioc 0 rc)).prod (area • outerTransverseMeasure))) =
    ∫ z, f z ∂((volume.restrict (Ioc 0 R)).prod (area • outerTransverseMeasure)) := by
  let g := fun z : ℝ × Transverse => A z.1 * f (ξ z.1, z.2)
  have hg : ContinuousOn g (Icc 0 rc ×ˢ univ) :=
    (hA.comp continuous_fst.continuousOn (fun _ (hz : _ ∈ Icc 0 rc ×ˢ univ) => hz.1)).mul
      (hf.comp ((hξ.comp continuous_fst.continuousOn
        (fun _ (hz : _ ∈ Icc 0 rc ×ˢ univ) => hz.1)).prodMk
        continuous_snd.continuousOn) fun _ hz => ⟨hmap hz.1, hz.2⟩)
  change (∫ z : ℝ × Transverse, g (z.1, z.2.1 + shift z.1, z.2.2)
    ∂((volume.restrict (Ioc 0 rc)).prod (area • outerTransverseMeasure))) = _
  rw [integral_joined_strip_shift 0 rc area hg hs,
    integral_prod_symm _ (joined_compact_strip_integrable area hg),
    integral_prod_symm _ (joined_compact_strip_integrable area hf)]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun z => ?_
  change (∫ x in Ioc 0 rc, g (x, z)) = ∫ x in Ioc 0 R, f (x, z)
  rw [← intervalIntegral.integral_of_le hrc, ← intervalIntegral.integral_of_le hR]
  have hslice : ContinuousOn (fun u => f (u, z)) (Icc 0 R) :=
    hf.comp (continuous_id.prodMk continuous_const).continuousOn
      fun _ hu => ⟨hu, mem_univ _⟩
  simpa only [g, Function.comp_apply, mul_comm (A _), hξ₀, hξc] using
    (intervalIntegral.integral_comp_mul_deriv''
      (by rwa [uIcc_of_le hrc] : ContinuousOn ξ (uIcc 0 rc))
      (by simpa only [min_eq_left hrc, max_eq_right hrc] using
        fun r hr => (hclock r hr).hasDerivWithinAt)
      (by rwa [uIcc_of_le hrc] : ContinuousOn A (uIcc 0 rc))
      (hslice.mono (by rw [uIcc_of_le hrc]; exact hmap.image_subset)))

private theorem joined_area_toReal (R : ℝ) :
    (joinedAngularArea R : ℝ) = ((volume : Measure Space).toSphere univ).toReal * R ^ 2 := by
  simp only [joinedAngularArea, NNReal.coe_mul, ENNReal.coe_toNNReal_eq_toReal,
    Real.coe_toNNReal _ (sq_nonneg _)]

/-- The physical polar source integral in strip coordinates, with the same
round sphere normalization as the joined energy. -/
theorem integral_ballForcingMeasure_eq_strip {R S : ℝ} (hS : S ≠ 0)
    (k : ℝ × Transverse → ℝ) (ρ : C(BallForcingDomain R, ℝ)) (hρ : ∀ z, 0 ≤ ρ z)
    (w : ℝ × Transverse → ℝ) (hw : ∀ z : BallForcingDomain R,
      w (z.1.1, z.1.2, z.2) = ρ z) :
    (∫ z, k (z.1.1, z.1.2, z.2) ∂ballForcingMeasure R ρ) =
      ∫ z, (w z * Real.sinh z.1 ^ 2 / S ^ 2) * k z
        ∂((volume.restrict (Ioc 0 R)).prod (joinedAngularArea S • outerTransverseMeasure)) := by
  let σ := (volume : Measure Space).toSphere univ
  have hm : Measurable (fun z : BallForcingDomain R =>
      σ * ENNReal.ofReal (ρ z * Real.sinh z.1.1 ^ 2)) :=
    measurable_const.mul (ρ.continuous.mul
      ((Real.continuous_sinh.comp (continuous_subtypeVal.comp
        (continuous_fst.comp continuous_fst))).pow 2)).measurable.ennreal_ofReal
  rw [ballForcingMeasure_eq_withDensity, integral_withDensity_eq_integral_toReal_smul hm
    (Filter.Eventually.of_forall fun _ =>
      ENNReal.mul_lt_top (measure_lt_top _ _) ENNReal.ofReal_lt_top)]
  rw [Measure.prod_smul_right, integral_smul_nnreal_measure, NNReal.smul_def, joined_area_toReal]
  rw [smul_eq_mul, ← (joined_strip_measure_preserving 0 R).integral_comp (joined_strip_embedding 0 R),
    ← integral_const_mul]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun z => ?_
  dsimp only
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (mul_nonneg (hρ z) (sq_nonneg _)),
    smul_eq_mul]
  change _ = _ * ((w (z.1.1, z.1.2, z.2) * _ / _) * _)
  rw [hw]
  field_simp
  dsimp only [σ]
  ring

/-- The physical shell source integral in strip coordinates. -/
theorem integral_shellForcingMeasure_eq_strip (a b R : ℝ) (k : ℝ × Transverse → ℝ)
    (ρ : C(UnitSphere, ℝ)) (hρ : ∀ y, 0 ≤ ρ y) :
    (∫ z, k (z.1.1, z.1.2, z.2) ∂shellForcingMeasure a b R ρ) =
      ∫ z, ρ z.2.2 * k z
        ∂((volume.restrict (Ioc a b)).prod (joinedAngularArea R • outerTransverseMeasure)) := by
  let σ := (volume : Measure Space).toSphere univ
  have hm : Measurable (fun z : ShellForcingDomain a b =>
      σ * ENNReal.ofReal (ρ z.2 * R ^ 2)) :=
    measurable_const.mul (((ρ.continuous.comp continuous_snd).mul
      continuous_const).measurable.ennreal_ofReal)
  rw [shellForcingMeasure_eq_withDensity, integral_withDensity_eq_integral_toReal_smul hm
    (Filter.Eventually.of_forall fun _ =>
      ENNReal.mul_lt_top (measure_lt_top _ _) ENNReal.ofReal_lt_top)]
  rw [Measure.prod_smul_right, integral_smul_nnreal_measure, NNReal.smul_def, joined_area_toReal]
  rw [smul_eq_mul, ← (joined_strip_measure_preserving a b).integral_comp (joined_strip_embedding a b),
    ← integral_const_mul]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun z => ?_
  dsimp only
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (mul_nonneg (hρ z.2) (sq_nonneg _)),
    smul_eq_mul]
  ring


/-- The real trace of a finite sum of modal amplitudes. -/
@[expose] noncomputable def joinedModalTrace {ι : Type*} (s : Finset ι)
    (m : ι → ℤ × ℤ) (Y : ι → Space → ℝ) (u : ι → ℝ → ℂ)
    (r : ℝ) (θ : OuterTorus) (y : Space) : ℝ :=
  ∑ i ∈ s, matchedTorusPair (m i) θ (Y i y) (u i r)

/-- The finite modal trace is continuous jointly in radius, phase and angle. -/
theorem continuousOn_joinedModalTrace {ι : Type*} (s : Finset ι) {S : Set ℝ}
    {m : ι → ℤ × ℤ} {Y : ι → Space → ℝ} {u : ι → ℝ → ℂ}
    (hY : ∀ i ∈ s, Continuous (Y i)) (hu : ∀ i ∈ s, ContinuousOn (u i) S) :
    ContinuousOn (fun z : ℝ × Transverse => joinedModalTrace s m Y u z.1 z.2.1 z.2.2)
      (S ×ˢ univ) :=
  continuousOn_finsetSum s fun i hi => continuousOn_matchedTorusPair_transverse (hu i hi) _ (hY i hi)

/-- The normalized finite ball source has exactly the physical source integral
after removal of the conjugation and clock factors. The formula includes
phase-independent polar weights, including the weights centered at any angle. -/
theorem integral_joined_ball_modal_source {ι : Type*} (s : Finset ι)
    {ε α rc R S : ℝ} {v ξ q : ℝ → ℝ} {Ω : ℝ × ℝ}
    {m : ι → ℤ × ℤ} {l : ι → ℕ} {Y : ι → Space → ℝ} {h : ι → ℝ → ℂ}
    (hε : ε ≠ 0) (hrc : 0 < rc) (hR : 0 < R) (hS : S ≠ 0)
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
    (hY : ∀ i ∈ s, Continuous (Y i)) (hh : ∀ i ∈ s, ContinuousOn (h i) (Icc 0 R))
    (w : ℝ × UnitSphere → ℝ) (hw : ContinuousOn w (Icc 0 R ×ˢ univ))
    (ρ : C(BallForcingDomain R, ℝ)) (hρ : ∀ z, 0 ≤ ρ z)
    (hρw : ∀ z : BallForcingDomain R, ρ z = w (z.1.1, z.2)) :
    let A := fun x => radialA α (v x)
    let physical := joinedModalTrace s m Y (fun i x => (A x : ℂ) * (x : ℂ) ^ l i * h i x)
    let source := fun z : ℝ × Transverse =>
      joinedModalTrace s m Y (fun i r =>
        normalizedBallModeFactor α (matchedBallFrequency (m i) Ω ε) rc v ξ r *
          ((A (ξ r) : ℂ) ^ 2 * (ξ r : ℂ) ^ l i * h i (ξ r))) z.1 z.2.1 z.2.2 /
          (joinedRegularAmplitude rc ξ q z.1 * A (ξ z.1))
    let μ := (volume.restrict (Ioc 0 rc)).prod (joinedAngularArea S • outerTransverseMeasure)
    let integrand := fun z : ℝ × Transverse =>
      ballPhysicalDensity S (w (ξ z.1, z.2.2)) (ξ z.1) (A (ξ z.1)) * source z ^ 2
    AEMeasurable source μ ∧ Integrable integrand μ ∧
      (∫ z, integrand z ∂μ) =
        ∫ z, physical z.1.1 z.1.2 z.2 ^ 2 ∂ballForcingMeasure R ρ := by
  intro A physical source μ integrand
  let H := radialConjugationShift α rc (v ∘ ξ)
  let shift := fun r => outerPhaseShift (ballPhysicalTorusVelocity Ω ε) (-H r)
  let k := fun z : ℝ × Transverse => physical z.1 z.2.1 z.2.2
  let f := fun z : ℝ × Transverse => (w (z.1, z.2.2) * Real.sinh z.1 ^ 2 / S ^ 2) * k z ^ 2
  let K := fun z : ℝ × Transverse => (ξ z.1, z.2.1 + shift z.1, z.2.2)
  have hH : Continuous H :=
    intervalIntegral.continuous_primitive (fun a b =>
      ((continuous_const.mul hvξ).sub continuous_const).intervalIntegrable a b) rc
  have hs : Continuous shift := by
    unfold shift outerPhaseShift
    exact ((AddCircle.continuous_mk' 1).comp (continuous_const.mul hH.neg)).prodMk
      ((AddCircle.continuous_mk' 1).comp (continuous_const.mul hH.neg))
  have hk : ContinuousOn k (Icc 0 R ×ˢ univ) :=
    continuousOn_joinedModalTrace s hY fun i hi =>
      ((Complex.continuous_ofReal.comp hA).mul (Complex.continuous_ofReal.pow _)).continuousOn.mul
        (hh i hi)
  have hK : ContinuousOn K (Icc 0 rc ×ˢ univ) :=
    (hξ.comp continuous_fst.continuousOn (fun _ (hz : _ ∈ Icc 0 rc ×ˢ univ) => hz.1)).prodMk
      (((continuous_fst.comp continuous_snd).add (hs.comp continuous_fst)).continuousOn.prodMk
        (continuous_snd.comp continuous_snd).continuousOn)
  have hKmap : MapsTo K (Icc 0 rc ×ˢ univ) (Icc 0 R ×ˢ univ) :=
    fun _ hz => ⟨hmap hz.1, mem_univ _⟩
  have hf : ContinuousOn f (Icc 0 R ×ˢ univ) :=
    (((hw.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)).continuousOn
      fun _ (hz : _ ∈ Icc 0 R ×ˢ univ) => ⟨hz.1, mem_univ _⟩).mul
      ((Real.continuous_sinh.comp continuous_fst).continuousOn.pow 2)).div_const _).mul (hk.pow 2)
  have hAξ : ContinuousOn (A ∘ ξ) (Icc 0 rc) := hA.comp_continuousOn hξ
  have hsource : source =ᵐ[μ] k ∘ K := by
    have hae : ∀ᵐ z ∂μ, z.1 ∈ Ioo 0 rc := by
      dsimp only [μ]
      rw [← restrict_Ioo_eq_restrict_Ioc, Measure.restrict_prod_eq_prod_univ]
      exact (ae_restrict_mem (measurableSet_Ioo.prod MeasurableSet.univ)).mono fun _ hz => hz.1
    filter_upwards [hae] with z hz
    have hd := joinedRegularAmplitude_eq_radialConjugationAmplitude hz.2.le
      (fun r hr => hpos r ⟨hz.1.trans_le hr.1, hr.2⟩)
      (hAξ.mono fun r hr => ⟨hz.1.le.trans hr.1, hr.2⟩)
      (fun r hr => hclock r ⟨hz.1.trans_le hr.1, hr.2⟩)
      (fun r hr => hq r ⟨hz.1.trans_le hr.1, hr.2⟩)
    dsimp only [source, k, K, physical, joinedModalTrace, Function.comp_apply]
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i hi
    simp only [mul_assoc]
    simpa only [mul_assoc] using matchedTorusPair_normalizedBallModeSource_div
      (v := v) (m i) Ω hε (hA₀ z.1 hz) hd z.2.1 (Y i z.2.2)
        ((ξ z.1 : ℂ) ^ l i * h i (ξ z.1))
  have he : integrand =ᵐ[μ] fun z => A (ξ z.1) * f (K z) := by
    filter_upwards [hsource] with z hz
    dsimp only [integrand, ballPhysicalDensity, f, K, Function.comp_apply] at *
    rw [hz]
    ring
  have hm := (joined_compact_strip_integrable (joinedAngularArea S) (hk.comp hK hKmap)).aemeasurable
  refine ⟨hm.congr hsource.symm, ?_, ?_⟩
  · exact (joined_compact_strip_integrable (joinedAngularArea S)
      ((hAξ.comp continuous_fst.continuousOn
        (fun _ (hz : _ ∈ Icc 0 rc ×ˢ univ) => hz.1)).mul
        (hf.comp hK hKmap))).congr he.symm
  · exact (integral_congr_ae he).trans
      ((integral_joined_clock_phase_change hrc.le hR.le (joinedAngularArea S)
        hξ hAξ hmap hξ₀ hξc (fun r hr => hclock r ⟨hr.1, hr.2.le⟩) hs.continuousOn hf).trans
      (integral_ballForcingMeasure_eq_strip hS (fun z => k z ^ 2) ρ hρ
        (fun z => w (z.1, z.2.2)) (fun z => (hρw z).symm)).symm)

/-- The finite shell source has the same weighted integral in the strip
and in the forcing space, with angular area at the physical shell radius. -/
theorem integral_joined_shell_modal_source {ι : Type*} (s : Finset ι)
    (a b R : ℝ) (m : ι → ℤ × ℤ) (Y : ι → Space → ℝ) (g : ι → ℝ → ℂ)
    (ρ : C(UnitSphere, ℝ)) (hρ : ∀ y, 0 ≤ ρ y) :
    (∫ z : ℝ × Transverse, ρ z.2.2 * joinedModalTrace s m Y g z.1 z.2.1 z.2.2 ^ 2
      ∂((volume.restrict (Ioc a b)).prod (joinedAngularArea R • outerTransverseMeasure))) =
      ∫ z, joinedModalTrace s m Y g z.1.1 z.1.2 z.2 ^ 2 ∂shellForcingMeasure a b R ρ :=
  (integral_shellForcingMeasure_eq_strip a b R
    (fun z => joinedModalTrace s m Y g z.1 z.2.1 z.2.2 ^ 2) ρ hρ).symm


private theorem matchedTorusPair_div_real (m : ℤ × ℤ) (θ : OuterTorus) (Y d : ℝ) (u : ℂ) :
    matchedTorusPair m θ Y u / d = matchedTorusPair m θ Y (u / (d : ℂ)) := by
  rw [div_eq_inv_mul, ← matchedTorusPair_real_mul, Complex.ofReal_inv, div_eq_inv_mul]

/-- Undo the normalization of the finite interior field. The radial, time,
scalar and angular slots are those of the physical finite sum at the inverse
phase translation. -/
theorem joined_ball_modal_energy_slots {ι : Type*} (s : Finset ι)
    {ε α a R K S rc r : ℝ} {v ξ q : ℝ → ℝ} {c : OuterCoefficients}
    {m : ι → ℤ × ℤ} {Ω : ℝ × ℝ} {l : ι → ℕ} {Y : ι → Space → ℝ}
    {h g : ι → ℝ → ℂ}
    (f : ∀ i, PhysicalJoinedDirichletMode ε α a R K S v c (m i) Ω (l i) (Y i) (h i) (g i))
    (hε : ε ≠ 0) (hrc : 0 < rc) (hr : r ∈ Icc 0 rc)
    (hξc : 0 < ξ rc) (hξr : 0 < ξ r) (hq : Continuous q) (hvξ : Continuous (v ∘ ξ))
    (hmap : MapsTo ξ (Icc 0 rc) (Icc (-R) R))
    (hA : radialA α (v (ξ r)) ≠ 0) (hξ : HasDerivAt ξ (radialA α (v (ξ r))) r)
    (hq' : q r = (1 - radialA α (v (ξ r))) * Real.coth (ξ r) +
      radialA α (v (ξ r)) - radialConjugationB α)
    (hY : ∀ i ∈ s, ContDiff ℝ ∞ (Y i)) (θ : OuterTorus) (y : UnitSphere) :
    let H := radialConjugationShift α rc (v ∘ ξ)
    let B := fun i => (f i).ballClockAmplitude rc ξ q H
    let d := joinedRegularAmplitude rc ξ q r
    let A := radialA α (v (ξ r))
    let ν := fun i => matchedBallFrequency (m i) Ω ε
    let ψ := θ + outerPhaseShift (ballPhysicalTorusVelocity Ω ε) (-H r)
    let P := fun i (x : ℝ) => (x : ℂ) ^ l i * (f i).ballAmplitude x
    let J := fun i (x : ℝ) => (l i : ℂ) * (x : ℂ) ^ (l i - 1) * (f i).ballAmplitude x +
      (x : ℂ) ^ l i * (f i).ballSlope x
    let V := fun P i x => Complex.I * (ν i : ℂ) * P i x
    let u := joinedModalTrace s m Y B r θ y / d
    let Dt := joinedModalTrace s m Y (V B) r θ y / d
    let Ur := joinedModalTrace s m Y (fun i => derivWithin (B i) (Icc 0 rc)) r θ y
    u = joinedModalTrace s m Y P (ξ r) ψ y ∧
    Dt = joinedModalTrace s m Y (V P) (ξ r) ψ y ∧
    ((Ur / d - (Real.sqrt (1 + 2 * α) - (1 + 2 * α) * v (ξ r)) * Dt -
      (Real.coth (ξ r) - radialConjugationB α) * u) / A) =
      joinedModalTrace s m Y J (ξ r) ψ y ∧
    ‖outerRotationGradient 1 (joinedModalTrace s m Y B r θ) y‖ /
      (|d| * Real.sinh (ξ r)) =
      ‖outerRotationGradient 1 (joinedModalTrace s m Y P (ξ r) ψ) y‖ / Real.sinh (ξ r) := by
  intro H B d A ν ψ P J V u Dt Ur
  let L := radialConjugationLogRate α (ξ r)
  let T := radialConjugationShiftRate α (v (ξ r))
  have hd : 0 < d := by
    dsimp only [d, joinedRegularAmplitude]
    exact mul_pos (Real.sinh_pos_iff.mpr hξr)
      (div_pos (Real.exp_pos _) (Real.sinh_pos_iff.mpr hξc))
  have hH : HasDerivAt H T r :=
    ((continuous_const.mul hvξ).sub continuous_const).integral_hasStrictDerivAt rc r
      |>.hasDerivAt
  have hB (i : ι) : B i r = ballToShellModeFactor (ν i) (joinedRegularAmplitude rc ξ q) H r *
      P i (ξ r) := rfl
  have hscalar (i : ι) (z : Space) :
      matchedTorusPair (m i) θ (Y i z) (B i r) =
        d * matchedTorusPair (m i) ψ (Y i z) (P i (ξ r)) := by
    rw [hB]
    exact matchedTorusPair_ballToShell (m i) Ω hε θ (Y i z) _ _ _ _
  have ht (i : ι) :
      matchedTorusPair (m i) θ (Y i y) (V B i r) =
        d * matchedTorusPair (m i) ψ (Y i y) (V P i (ξ r)) := by
    dsimp only [V]
    rw [hB, show Complex.I * (ν i : ℂ) *
        (ballToShellModeFactor (ν i) (joinedRegularAmplitude rc ξ q) H r * P i (ξ r)) =
      ballToShellModeFactor (ν i) (joinedRegularAmplitude rc ξ q) H r *
        (Complex.I * (ν i : ℂ) * P i (ξ r)) by ring]
    exact matchedTorusPair_ballToShell (m i) Ω hε θ (Y i y) _ _ _ _
  have hu' : ∀ z : Space, joinedModalTrace s m Y B r θ z =
      d * joinedModalTrace s m Y P (ξ r) ψ z := by
    intro z
    simp only [joinedModalTrace, Finset.mul_sum, hscalar]
  have hu : u = joinedModalTrace s m Y P (ξ r) ψ y := by
    dsimp only [u]
    rw [hu', mul_div_cancel_left₀ _ hd.ne']
  have hDt : Dt = joinedModalTrace s m Y (V P) (ξ r) ψ y := by
    dsimp only [Dt, joinedModalTrace]
    simp only [ht, ← Finset.mul_sum, mul_div_cancel_left₀ _ hd.ne']
  refine ⟨hu, hDt, ?_, ?_⟩
  · have hT : Real.sqrt (1 + 2 * α) - (1 + 2 * α) * v (ξ r) = -T := by
      dsimp only [T, radialConjugationShiftRate]
      ring
    rw [hT]
    change (Ur / d - (-T) * Dt - L * u) / A = _
    dsimp only [Ur, Dt, u, joinedModalTrace]
    simp only [Finset.sum_div, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    simp only [matchedTorusPair_div_real, ← matchedTorusPair_real_mul,
      ← matchedTorusPair_sub_amplitude, Complex.ofReal_neg, V]
    have he := (f i).ballClockAmplitude_radial_energy_slot hmap hr
      ((uniqueDiffOn_Icc hrc) r hr) hq hξr.ne' hd.ne' hA hξ hq' hH
    change ((derivWithin (B i) (Icc 0 rc) r -
      ((L : ℂ) - Complex.I * (ν i : ℂ) * (T : ℂ)) * B i r) / (d : ℂ)) / (A : ℂ) =
      Complex.exp (-(Complex.I * (ν i : ℂ)) * (H r : ℂ)) * J i (ξ r) at he
    have hid :
        (derivWithin (B i) (Icc 0 rc) r / (d : ℂ) -
          -(T : ℂ) * (Complex.I * (ν i : ℂ) * B i r / (d : ℂ)) -
          (L : ℂ) * (B i r / (d : ℂ))) / (A : ℂ) =
        ((derivWithin (B i) (Icc 0 rc) r -
          ((L : ℂ) - Complex.I * (ν i : ℂ) * (T : ℂ)) * B i r) / (d : ℂ)) / (A : ℂ) := by
      ring
    rw [hid, he]
    have hp := matchedTorusPair_ballToShell (m i) Ω hε θ (Y i y)
      (fun _ => 1) H r (J i (ξ r))
    simpa only [ballToShellModeFactor, Complex.ofReal_one, one_mul] using hp
  · have hG (u : ι → ℝ → ℂ) (x : ℝ) (φ : OuterTorus) :
        outerRotationGradient 1 (joinedModalTrace s m Y u x φ) y =
          ∑ i ∈ s, matchedTorusPair (m i) φ 1 (u i x) • outerRotationGradient 1 (Y i) y := by
      unfold joinedModalTrace
      rw [outerRotationGradient_finset_sum s 1
        (F := fun i z => matchedTorusPair (m i) φ (Y i z) (u i x))
        (fun i hi => (hY i hi).mul contDiff_const) (y : Space)]
      exact Finset.sum_congr rfl fun i hi =>
        outerRotationGradient_matchedTorusPair 1 (m i) φ (hY i hi) (u i x) y
    have he (i : ι) : matchedTorusPair (m i) θ 1 (B i r) =
        d * matchedTorusPair (m i) ψ 1 (P i (ξ r)) := by
      rw [hB]
      exact matchedTorusPair_ballToShell (m i) Ω hε θ 1 _ _ _ _
    rw [hG, hG]
    simp only [he, mul_smul, ← Finset.smul_sum, norm_smul, Real.norm_eq_abs]
    rw [mul_div_mul_left _ _ (abs_pos.mpr hd.ne').ne']


/-- The physical energy density with the radial volume factor included.
The angular slot uses the unit-sphere rotation gradient. Its hyperbolic
scale cancels the radial volume factor. -/
@[expose] noncomputable def joinedBallModalEnergyDensity {ι : Type*} (s : Finset ι)
    (m : ι → ℤ × ℤ) (Y : ι → Space → ℝ) (P J V : ι → ℝ → ℂ)
    (z : ℝ × Transverse) : ℝ :=
  Real.sinh z.1 ^ 2 *
    (joinedModalTrace s m Y J z.1 z.2.1 z.2.2 ^ 2 +
      joinedModalTrace s m Y V z.1 z.2.1 z.2.2 ^ 2 +
      joinedModalTrace s m Y P z.1 z.2.1 z.2.2 ^ 2) +
    ‖outerRotationGradient 1 (joinedModalTrace s m Y P z.1 z.2.1) z.2.2‖ ^ 2

private theorem continuousOn_joinedBallModalEnergyDensity {ι : Type*} (s : Finset ι)
    {S : Set ℝ} {m : ι → ℤ × ℤ} {Y : ι → Space → ℝ} {P J V : ι → ℝ → ℂ}
    (hY : ∀ i ∈ s, ContDiff ℝ ∞ (Y i))
    (hP : ∀ i ∈ s, ContinuousOn (P i) S) (hJ : ∀ i ∈ s, ContinuousOn (J i) S)
    (hV : ∀ i ∈ s, ContinuousOn (V i) S) :
    ContinuousOn (joinedBallModalEnergyDensity s m Y P J V) (S ×ˢ univ) := by
  have hYc (i : ι) (hi : i ∈ s) := (hY i hi).continuous
  have hgrad : ContinuousOn (fun z : ℝ × Transverse =>
      outerRotationGradient 1 (joinedModalTrace s m Y P z.1 z.2.1) z.2.2) (S ×ˢ univ) := by
    apply (continuousOn_finsetSum s (fun i hi =>
      continuousOn_outerRotationGradient_matchedTorusPair_transverse (hP i hi) 1 _ (hY i hi))).congr
    intro z _
    exact outerRotationGradient_finset_sum s 1 (fun i hi => (hY i hi).mul contDiff_const) z.2.2
  exact (((Real.continuous_sinh.comp continuous_fst).continuousOn.pow 2).mul
    ((((continuousOn_joinedModalTrace s hYc hJ).pow 2).add
      ((continuousOn_joinedModalTrace s hYc hV).pow 2)).add
      ((continuousOn_joinedModalTrace s hYc hP).pow 2))).add (hgrad.norm.pow 2)

/-- The ball energy in the multiplier estimate is integrable and agrees
with the physical energy of the same finite sum. The input amplitudes may
be any extensions having the prescribed jets on the closed clock interval. -/
theorem integral_joined_ball_modal_energy {ι : Type*} (s : Finset ι)
    {ε α a R K S rc : ℝ} {v ξ q : ℝ → ℝ} {c : OuterCoefficients}
    {m : ι → ℤ × ℤ} {Ω : ℝ × ℝ} {l : ι → ℕ} {Y : ι → Space → ℝ}
    {h g B U : ι → ℝ → ℂ}
    (f : ∀ i, PhysicalJoinedDirichletMode ε α a R K S v c (m i) Ω (l i) (Y i) (h i) (g i))
    (hε : ε ≠ 0) (hrc : 0 < rc) (hR : 0 < R) (hS : S ≠ 0)
    (hξ : ContinuousOn ξ (Icc 0 rc)) (hξ₀ : ξ 0 = 0) (hξc : ξ rc = R)
    (hmap : MapsTo ξ (Icc 0 rc) (Icc 0 R)) (hpos : ∀ r ∈ Ioc 0 rc, 0 < ξ r)
    (hq : Continuous q) (hvξ : Continuous (v ∘ ξ))
    (hA : ContinuousOn (fun r => radialA α (v (ξ r))) (Icc 0 rc))
    (hA₀ : ∀ r ∈ Ioc 0 rc, radialA α (v (ξ r)) ≠ 0)
    (hclock : ∀ r ∈ Ioc 0 rc, HasDerivAt ξ (radialA α (v (ξ r))) r)
    (hq' : ∀ r ∈ Ioc 0 rc, q r = (1 - radialA α (v (ξ r))) * Real.coth (ξ r) +
      radialA α (v (ξ r)) - radialConjugationB α)
    (hY : ∀ i ∈ s, ContDiff ℝ ∞ (Y i))
    (hB : ∀ i ∈ s, EqOn (B i)
      ((f i).ballClockAmplitude rc ξ q (radialConjugationShift α rc (v ∘ ξ))) (Icc 0 rc))
    (hU : ∀ i ∈ s, EqOn (U i) (derivWithin
      ((f i).ballClockAmplitude rc ξ q (radialConjugationShift α rc (v ∘ ξ)))
        (Icc 0 rc)) (Icc 0 rc))
    (w : ℝ × UnitSphere → ℝ) (hw : ContinuousOn w (Icc 0 R ×ˢ univ)) :
    let A := fun r => radialA α (v (ξ r))
    let ν := fun i => matchedBallFrequency (m i) Ω ε
    let V := fun P i x => Complex.I * (ν i : ℂ) * P i x
    let P := fun i (x : ℝ) => (x : ℂ) ^ l i * (f i).ballAmplitude x
    let J := fun i (x : ℝ) => (l i : ℂ) * (x : ℂ) ^ (l i - 1) * (f i).ballAmplitude x +
      (x : ℂ) ^ l i * (f i).ballSlope x
    let μ := fun t => (volume.restrict (Ioc 0 t)).prod (joinedAngularArea S • outerTransverseMeasure)
    let d := joinedRegularAmplitude rc ξ q
    let e := fun z : ℝ × Transverse =>
      let j := ballOrbitFields (ballPhysicalTorusVelocity Ω ε)
        (joinedModalTrace s m Y B) (joinedModalTrace s m Y U) (joinedModalTrace s m Y (V B)) z.2.1 z.2.2
      let u := j.F z.1 0 / d z.1
      let Dt := j.V z.1 0 / d z.1
      let fξ := (j.U z.1 0 / d z.1 -
        (Real.sqrt (1 + 2 * α) - (1 + 2 * α) * v (ξ z.1)) * Dt -
        (Real.coth (ξ z.1) - radialConjugationB α) * u) / A z.1
      let G := ‖j.G z.1 0‖ / (|d z.1| * Real.sinh (ξ z.1))
      ballPhysicalDensity S (w (ξ z.1, z.2.2)) (ξ z.1) (A z.1) *
        (fξ ^ 2 + Dt ^ 2 + u ^ 2 + G ^ 2)
    Integrable e (μ rc) ∧
      (∫ z, e z ∂μ rc) =
        ∫ z, w (z.1, z.2.2) / S ^ 2 * joinedBallModalEnergyDensity s m Y P J (V P) z ∂μ R := by
  intro A ν V P J μ d e
  let H := radialConjugationShift α rc (v ∘ ξ)
  let shift := fun r => outerPhaseShift (ballPhysicalTorusVelocity Ω ε) (-H r)
  let k := fun z : ℝ × Transverse => (ξ z.1, z.2.1 + shift z.1, z.2.2)
  let E := fun z : ℝ × Transverse =>
    w (z.1, z.2.2) / S ^ 2 * joinedBallModalEnergyDensity s m Y P J (V P) z
  have hH : Continuous H :=
    intervalIntegral.continuous_primitive (fun a b =>
      ((continuous_const.mul hvξ).sub continuous_const).intervalIntegrable a b) rc
  have hs : Continuous shift := by
    unfold shift outerPhaseShift
    exact ((AddCircle.continuous_mk' 1).comp (continuous_const.mul hH.neg)).prodMk
      ((AddCircle.continuous_mk' 1).comp (continuous_const.mul hH.neg))
  have hsub : Icc 0 R ⊆ Icc (-R) R := fun _ hz => ⟨(neg_nonpos.mpr hR.le).trans hz.1, hz.2⟩
  have hquot (i : ι) : ContinuousOn (f i).ballAmplitude (Icc 0 R) :=
    (HasDerivWithinAt.continuousOn (f i).regular.hasDerivWithinAt_position).mono hsub
  have hP (i : ι) : ContinuousOn (P i) (Icc 0 R) :=
    (Complex.continuous_ofReal.pow _).continuousOn.mul (hquot i)
  have hJ (i : ι) : ContinuousOn (J i) (Icc 0 R) :=
    (((Complex.continuous_ofReal.pow _).continuousOn.const_mul _).mul (hquot i)).add
      ((Complex.continuous_ofReal.pow _).continuousOn.mul ((f i).regular.continuous_velocity.mono hsub))
  have hE : ContinuousOn E (Icc 0 R ×ˢ univ) :=
    ((hw.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)).continuousOn
      fun _ (hz : _ ∈ Icc 0 R ×ˢ univ) => ⟨hz.1, mem_univ _⟩).div_const _).mul
      (continuousOn_joinedBallModalEnergyDensity s hY (fun i _ => hP i) (fun i _ => hJ i)
        (fun i _ => (hP i).const_mul _))
  have hk : ContinuousOn k (Icc 0 rc ×ˢ univ) :=
    (hξ.comp continuous_fst.continuousOn (fun _ (hz : _ ∈ Icc 0 rc ×ˢ univ) => hz.1)).prodMk
      (((continuous_fst.comp continuous_snd).add (hs.comp continuous_fst)).continuousOn.prodMk
        (continuous_snd.comp continuous_snd).continuousOn)
  have he : e =ᵐ[μ rc] fun z => A z.1 * E (k z) := by
    filter_upwards [joined_strip_ae_mem 0 rc (joinedAngularArea S)] with z hz
    let B₀ := fun i => (f i).ballClockAmplitude rc ξ q H
    let U₀ := fun i => derivWithin (B₀ i) (Icc 0 rc)
    have hr := Ioc_subset_Icc_self hz
    have htrace {P₁ P₂ : ι → ℝ → ℂ} (hp : ∀ i ∈ s, P₁ i z.1 = P₂ i z.1) :
        joinedModalTrace s m Y P₁ z.1 z.2.1 = joinedModalTrace s m Y P₂ z.1 z.2.1 :=
      funext fun y => Finset.sum_congr rfl fun i hi => by rw [hp i hi]
    have hF := htrace (fun i hi => hB i hi hr)
    have hJ := htrace (fun i hi => hU i hi hr)
    have hV : joinedModalTrace s m Y (V B) z.1 z.2.1 =
        joinedModalTrace s m Y (V B₀) z.1 z.2.1 :=
      htrace (fun i hi => congrArg (fun t => Complex.I * (ν i : ℂ) * t) (hB i hi hr))
    obtain ⟨hu, ht, hj, hg⟩ := joined_ball_modal_energy_slots s f hε hrc hr
      (hξc.symm ▸ hR) (hpos z.1 hz) hq hvξ (hmap.mono_right hsub)
      (hA₀ z.1 hz) (hclock z.1 hz) (hq' z.1 hz) hY z.2.1 z.2.2
    change joinedModalTrace s m Y B₀ z.1 z.2.1 z.2.2 / d z.1 = _ at hu
    change joinedModalTrace s m Y (V B₀) z.1 z.2.1 z.2.2 / d z.1 = _ at ht
    change ((joinedModalTrace s m Y U₀ z.1 z.2.1 z.2.2 / d z.1 - _ - _) / A z.1) = _ at hj
    change ‖outerRotationGradient 1 (joinedModalTrace s m Y B₀ z.1 z.2.1) z.2.2‖ /
      (|d z.1| * Real.sinh (ξ z.1)) = _ at hg
    have hzero : outerPhaseShift (ballPhysicalTorusVelocity Ω ε) 0 = 0 := by
      simp [outerPhaseShift]
    simp only [e, ballOrbitFields, hzero, add_zero]
    rw [hF, hJ, hV, hj, hu, ht, hg]
    dsimp only [ballPhysicalDensity, E, k, joinedBallModalEnergyDensity, shift, H, P, J, V, ν]
    field_simp [(Real.sinh_pos_iff.mpr (hpos z.1 hz)).ne', hS]
  refine ⟨?_, ?_⟩
  · exact (joined_compact_strip_integrable (joinedAngularArea S)
      ((hA.comp continuous_fst.continuousOn
        (fun _ (hz : _ ∈ Icc 0 rc ×ˢ univ) => hz.1)).mul
        (hE.comp hk fun _ hz => ⟨hmap hz.1, mem_univ _⟩))).congr he.symm
  · rw [integral_congr_ae he]
    exact integral_joined_clock_phase_change hrc.le hR.le (joinedAngularArea S)
      hξ hA hmap hξ₀ hξc (fun r hr => hclock r ⟨hr.1, hr.2.le⟩) hs.continuousOn hE


/-- Squared shell norms are controlled by the unweighted shell norm, and a
density bounded below by one half gives the reverse comparison with factor two.
These bounds apply to every center and to each of the four physical slots. -/
theorem joined_shell_integral_weight_comparison {a b R : ℝ}
    {q : ℝ × Transverse → ℝ} (hq : ContinuousOn q (Icc a b ×ˢ univ))
    (ρ : C(UnitSphere, ℝ)) (hρ : ∀ y, ρ y ∈ Icc (1 / 2 : ℝ) 1) :
    let μ := (volume.restrict (Ioc a b)).prod (joinedAngularArea R • outerTransverseMeasure)
    (∫ z, ρ z.2.2 * q z ^ 2 ∂μ) ≤ ∫ z, q z ^ 2 ∂μ ∧
    (∫ z, q z ^ 2 ∂μ) ≤ 2 * (∫ z, ρ z.2.2 * q z ^ 2 ∂μ) := by
  intro μ
  have hqint := joined_compact_strip_integrable (joinedAngularArea R) (hq.pow 2)
  have hint := joined_compact_strip_integrable (joinedAngularArea R)
    (((ρ.continuous.comp (continuous_snd.comp continuous_snd)).continuousOn).mul (hq.pow 2))
  refine ⟨integral_mono hint hqint (fun z =>
    mul_le_of_le_one_left (sq_nonneg _) (hρ z.2.2).2), ?_⟩
  rw [← integral_const_mul]
  apply integral_mono hqint (hint.const_mul 2)
  intro z
  calc
    q z ^ 2 = 2 * ((1 / 2) * q z ^ 2) := by ring
    _ ≤ 2 * (ρ z.2.2 * q z ^ 2) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hρ z.2.2).1 (sq_nonneg _))
        zero_le_two

/-- The actual finite shell sums are continuous in the four physical slots.
In particular their angular slot uses the scaled rotation gradient at the
physical shell radius. -/
theorem continuousOn_joined_shell_energy_slots {ι : Type*} (s : Finset ι)
    {a b R : ℝ} {m : ι → ℤ × ℤ} {Ω : ℝ × ℝ} {Y : ι → Space → ℝ}
    {X U V : ι → ℝ → ℂ}
    (hY : ∀ i ∈ s, ContDiff ℝ ∞ (Y i))
    (hX : ∀ i ∈ s, ContinuousOn (X i) (Icc a b))
    (hU : ∀ i ∈ s, ContinuousOn (U i) (Icc a b))
    (hV : ∀ i ∈ s, ContinuousOn (V i) (Icc a b)) :
    let j := fun z : Transverse => outerOrbitFields R Ω
      (joinedModalTrace s m Y X) (joinedModalTrace s m Y U) (joinedModalTrace s m Y V) z.1 z.2
    ContinuousOn (fun z : ℝ × Transverse => (j z.2).F z.1 0) (Icc a b ×ˢ univ) ∧
    ContinuousOn (fun z : ℝ × Transverse => (j z.2).U z.1 0) (Icc a b ×ˢ univ) ∧
    ContinuousOn (fun z : ℝ × Transverse => (j z.2).V z.1 0) (Icc a b ×ˢ univ) ∧
    ContinuousOn (fun z : ℝ × Transverse => (j z.2).G z.1 0) (Icc a b ×ˢ univ) := by
  intro j
  have hzero : outerPhaseShift Ω 0 = 0 := by simp [outerPhaseShift]
  have hYc (i : ι) (hi : i ∈ s) := (hY i hi).continuous
  simp only [j, outerOrbitFields, hzero, add_zero]
  refine ⟨continuousOn_joinedModalTrace s hYc hX, continuousOn_joinedModalTrace s hYc hU,
    continuousOn_joinedModalTrace s hYc hV, ?_⟩
  apply (continuousOn_finsetSum s (fun i hi =>
    continuousOn_outerRotationGradient_matchedTorusPair_transverse (hX i hi) R _ (hY i hi))).congr
  intro z _
  exact outerRotationGradient_finset_sum s R (fun i hi => (hY i hi).mul contDiff_const) z.2.2


/-- The norm of a real square-integrable function in the completion is the
square root of the integral of its square. -/
theorem joined_norm_toLp_eq_sqrt_integral_sq {Z : Type*} [MeasurableSpace Z]
    {μ : Measure Z} {u : Z → ℝ} (hu : MemLp u 2 μ) :
    ‖hu.toLp u‖ = √(∫ z, u z ^ 2 ∂μ) := by
  rw [Lp.norm_toLp, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by simp)
    hu.aestronglyMeasurable, Real.sqrt_eq_rpow,
    integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun z => sq_nonneg (u z))
      hu.integrable_sq.aestronglyMeasurable, ENNReal.toReal_rpow]
  have he (z : Z) : ‖u z‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (u z ^ 2) := by
    rw [ENNReal.rpow_two, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
      Real.norm_eq_abs, sq_abs]
  simp only [ENNReal.toReal_ofNat, he]

/-- The norm in the joined source space adds the physical ball and shell
square-root integrals of the actual separated source. -/
theorem norm_joinedSeparatedSource_eq_integrals {R a b S : ℝ}
    (ρb : C(BallForcingDomain R, ℝ)) (ρx : C(UnitSphere, ℝ))
    {A : ℝ → ℂ} (hA : ContinuousOn A (Icc 0 R))
    (cb : BallForcingMode R →₀ ℂ) (cx : ShellForcingMode a b →₀ ℂ) :
    ‖joinedSeparatedSource (S := S) ρb ρx hA cb cx‖ =
      √(∫ z, ballForcingSum hA cb z ^ 2 ∂ballForcingMeasure R ρb) +
      √(∫ z, shellForcingSum cx z ^ 2 ∂shellForcingMeasure a b S ρx) := by
  unfold joinedSeparatedSource
  rw [WithLp.prod_norm_eq_of_L1]
  exact congrArg₂ (· + ·)
    (joined_norm_toLp_eq_sqrt_integral_sq
      (ContinuousMap.memLp (p := 2) (ballForcingMeasure R ρb) ℝ (ballForcingSum hA cb)))
    (joined_norm_toLp_eq_sqrt_integral_sq
      (ContinuousMap.memLp (p := 2) (shellForcingMeasure a b S ρx) ℝ (shellForcingSum cx)))


/-- The continuous shell density used at a localization center. -/
@[expose] noncomputable def joinedShellForcingWeight (ε R : ℝ) (N : ℕ) (ystar : UnitSphere) :
    C(UnitSphere, ℝ) :=
  ⟨fun y => ballInterfaceRho ε N R (y : Space) ystar,
    ((continuous_const.add (continuous_const.mul
      ((continuous_subtypeVal.sub continuous_const).norm.pow 2))).inv₀ fun y =>
        ne_of_gt (by
          change 0 < 1 + (ε ^ N * Real.exp ((1 - ε ^ 3) * R)) ^ 2 *
            ‖(y : Space) - ystar‖ ^ 2
          positivity))⟩

/-- The continuous physical polar density at any localization center.
The coordinate in this density is the hyperbolic radius. -/
noncomputable def joinedBallForcingWeight (ε R : ℝ) (N : ℕ) (ψ : ℝ → ℝ)
    (hψ : Continuous ψ) (hψ₀ : ∀ x, 0 ≤ ψ x) (ystar : UnitSphere) :
    C(BallForcingDomain R, ℝ) := by
  let x := fun z : BallForcingDomain R => (z.1.1 : ℝ)
  let p := fun z : BallForcingDomain R => ε ^ (2 * N) * ‖(z.2 : Space) - ystar‖ ^ 2
  have hx : Continuous x := continuous_subtypeVal.comp (continuous_fst.comp continuous_fst)
  have hp : Continuous p := continuous_const.mul
    (((continuous_subtypeVal.comp continuous_snd).sub continuous_const).norm.pow 2)
  exact ⟨fun z => radialWeightRho (radialWeightCutoff (p z) ε ψ id) (x z),
    (continuous_const.add (hp.mul ((hψ.comp hx).mul
      (Real.continuous_exp.comp (continuous_const.mul hx))))).inv₀ fun z =>
        ne_of_gt (by
          change 0 < 1 + ε ^ (2 * N) * ‖(z.2 : Space) - ystar‖ ^ 2 *
            (ψ (x z) * Real.exp ((2 - 2 * ε ^ 3) * x z))
          rw [Nat.mul_comm 2 N, pow_mul]
          positivity [hψ₀ (x z)])⟩

/-- At a clock point the physical polar density is the radius-dependent
localization density used by the ball multiplier. -/
theorem joinedBallForcingWeight_clock_apply {ε R : ℝ} {N : ℕ} {ψ ξ : ℝ → ℝ}
    (hψ : Continuous ψ) (hψ₀ : ∀ x, 0 ≤ ψ x) (ystar y : UnitSphere)
    (θ : OuterTorus) (r : ℝ) (hr : ξ r ∈ Icc 0 R) :
    joinedBallForcingWeight ε R N ψ hψ hψ₀ ystar ((⟨ξ r, hr⟩, θ), y) =
      radialWeightRho (radialWeightCutoff (ε ^ (2 * N) * ‖(y : Space) - ystar‖ ^ 2)
        ε ψ ξ) r := by
  unfold joinedBallForcingWeight
  rfl


/-- Both forcing weights are bounded between one half and one at a common
localization exponent for all centers. -/
theorem eventually_joinedForcingWeights_mem_Icc {ε R : ℝ} {ψ : ℝ → ℝ}
    (hε : 0 ≤ ε) (hε₁ : ε < 1) (hψ : Continuous ψ)
    (hψrange : ∀ x, ψ x ∈ Icc (0 : ℝ) 1) :
    ∀ᶠ N : ℕ in Filter.atTop, ∀ ystar : UnitSphere,
      (∀ z, joinedBallForcingWeight ε R N ψ hψ (fun x => (hψrange x).1) ystar z ∈
        Icc (1 / 2 : ℝ) 1) ∧
      (∀ y, joinedShellForcingWeight ε R N ystar y ∈ Icc (1 / 2 : ℝ) 1) := by
  let E := Real.exp ((1 - ε ^ 3) * R)
  have hlim : Filter.Tendsto (fun N : ℕ => ε ^ N * E) Filter.atTop (nhds 0) := by
    simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one hε hε₁).mul_const E
  filter_upwards [hlim.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with N hN
  have hNE : 0 ≤ ε ^ N * E := mul_nonneg (pow_nonneg hε _) (Real.exp_nonneg _)
  have hhalf : (ε ^ N * E) ^ 2 ≤ 1 / 4 := by
    have h := (show ε ^ N * E < 1 / 2 from hN).le
    nlinarith only [mul_le_mul h h hNE (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have hchord (y ystar : UnitSphere) : ‖(y : Space) - ystar‖ ^ 2 ≤ 4 := by
    have h := norm_sub_le (y : Space) (ystar : Space)
    rw [mem_sphere_zero_iff_norm.mp y.property, mem_sphere_zero_iff_norm.mp ystar.property] at h
    have hh := mul_le_mul h h (norm_nonneg _) (by norm_num : 0 ≤ (1 : ℝ) + 1)
    nlinarith only [hh]
  have hinv {w : ℝ} (hw : 0 ≤ w) (hw₁ : w ≤ 1) : (1 + w)⁻¹ ∈ Icc (1 / 2 : ℝ) 1 := by
    have hp : 0 < 1 + w := by linarith
    rw [← one_div]
    exact ⟨(le_div_iff₀ hp).2 (by linarith), (div_le_iff₀ hp).2 (by linarith)⟩
  intro ystar
  have hbound (y : UnitSphere) : (ε ^ N * E) ^ 2 * ‖(y : Space) - ystar‖ ^ 2 ≤ 1 := by
    calc
      _ ≤ (1 / 4 : ℝ) * 4 := mul_le_mul hhalf (hchord y ystar) (sq_nonneg _) (by norm_num)
      _ = 1 := by norm_num
  constructor
  · intro z
    change (1 + ε ^ (2 * N) * ‖(z.2 : Space) - ystar‖ ^ 2 *
      (ψ z.1.1 * Real.exp ((2 - 2 * ε ^ 3) * z.1.1)))⁻¹ ∈ Icc (1 / 2 : ℝ) 1
    have hpow : ε ^ (2 * N) = (ε ^ N) ^ 2 := by rw [Nat.mul_comm, pow_mul]
    rw [hpow]
    apply hinv (by positivity [(hψrange z.1.1).1])
    have hrate : 0 ≤ 2 - 2 * ε ^ 3 := by
      linarith only [pow_le_one₀ hε hε₁.le (n := 3)]
    have hex : Real.exp ((2 - 2 * ε ^ 3) * z.1.1) ≤ E ^ 2 := by
      dsimp only [E]
      rw [pow_two, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      linarith only [mul_le_mul_of_nonneg_left z.1.1.property.2 hrate]
    calc
      _ ≤ (ε ^ N) ^ 2 * ‖(z.2 : Space) - ystar‖ ^ 2 * E ^ 2 :=
        mul_le_mul_of_nonneg_left
          ((mul_le_of_le_one_left (Real.exp_nonneg _) (hψrange z.1.1).2).trans hex)
          (mul_nonneg (sq_nonneg _) (sq_nonneg _))
      _ = (ε ^ N * E) ^ 2 * ‖(z.2 : Space) - ystar‖ ^ 2 := by ring
      _ ≤ 1 := hbound z.2
  · intro y
    exact hinv (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (hbound y)


/-- The finite operator image on the ball agrees almost everywhere with the
normalized modal source used in the physical integral. This transfers the
comparison to the multiplier source, including cases where the operator at
an endpoint is defined separately. -/
theorem ball_operator_source_ae_eq_joinedModalTrace {ι E : Type*} (s : Finset ι)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ε α rc S : ℝ} {v ξ q : ℝ → ℝ} {Ω : ℝ × ℝ}
    {m : ι → ℤ × ℤ} {l : ι → ℕ} {Y : ι → Space → ℝ} {h : ι → ℝ → ℂ}
    (j : Transverse → BallFields E)
    (he : ∀ r ∈ Ioo 0 rc, ∀ z : Transverse,
      (localizedBallCoefficients α ξ (fun r => radialA α (v (ξ r)))).operator (j z) r 0 =
        ∑ i ∈ s, matchedTorusPair (m i) (z.1 + outerPhaseShift (ballPhysicalTorusVelocity Ω ε) 0)
          (Y i z.2) (normalizedBallModeFactor α (matchedBallFrequency (m i) Ω ε) rc v ξ r *
            ((radialA α (v (ξ r)) : ℂ) ^ 2 * (ξ r : ℂ) ^ l i * h i (ξ r)))) :
    let A := fun r => radialA α (v (ξ r))
    let b := localizedBallCoefficients α ξ A
    let d := joinedRegularAmplitude rc ξ q
    (fun z : ℝ × Transverse => b.operator (j z.2) z.1 0 / (d z.1 * A z.1)) =ᵐ[
        (volume.restrict (Ioc 0 rc)).prod (joinedAngularArea S • outerTransverseMeasure)]
      fun z => joinedModalTrace s m Y (fun i r =>
        normalizedBallModeFactor α (matchedBallFrequency (m i) Ω ε) rc v ξ r *
          ((A r : ℂ) ^ 2 * (ξ r : ℂ) ^ l i * h i (ξ r))) z.1 z.2.1 z.2.2 /
        (d z.1 * A z.1) := by
  intro A b d
  have hae : ∀ᵐ z ∂((volume.restrict (Ioc 0 rc)).prod (joinedAngularArea S • outerTransverseMeasure)),
      z.1 ∈ Ioo 0 rc := by
    rw [← restrict_Ioo_eq_restrict_Ioc, Measure.restrict_prod_eq_prod_univ]
    exact (ae_restrict_mem (measurableSet_Ioo.prod MeasurableSet.univ)).mono fun _ hz => hz.1
  filter_upwards [hae] with z hz
  have hzero : outerPhaseShift (ballPhysicalTorusVelocity Ω ε) 0 = 0 := by simp [outerPhaseShift]
  change b.operator (j z.2) z.1 0 / _ = _
  rw [he z.1 hz z.2, hzero, add_zero, joinedModalTrace]

/-- The actual shell operator image is continuous up to both endpoints and
its weighted physical integral is the squared finite forcing integral. -/
theorem joined_shell_operator_source_comparison {ι E : Type*} (s : Finset ι)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {a R : ℝ} {c : OuterCoefficients} {Ω : ℝ × ℝ}
    {m : ι → ℤ × ℤ} {Y : ι → Space → ℝ} {g : ι → ℝ → ℂ}
    (j : Transverse → OuterFields E)
    (he : ∀ x ∈ Icc a c.xc, ∀ z : Transverse, c.operator (j z) x 0 =
      ∑ i ∈ s, matchedTorusPair (m i) (z.1 + outerPhaseShift Ω 0) (Y i z.2) (g i x))
    (hY : ∀ i ∈ s, Continuous (Y i)) (hg : ∀ i ∈ s, ContinuousOn (g i) (Icc a c.xc))
    (ρ : C(UnitSphere, ℝ)) (hρ : ∀ y, 0 ≤ ρ y) :
    ContinuousOn (fun z : ℝ × Transverse => c.operator (j z.2) z.1 0) (Icc a c.xc ×ˢ univ) ∧
    (∫ z : ℝ × Transverse, ρ z.2.2 * (c.operator (j z.2) z.1 0) ^ 2
      ∂((volume.restrict (Ioc a c.xc)).prod (joinedAngularArea R • outerTransverseMeasure))) =
      ∫ z, joinedModalTrace s m Y g z.1.1 z.1.2 z.2 ^ 2 ∂shellForcingMeasure a c.xc R ρ := by
  have hzero : outerPhaseShift Ω 0 = 0 := by simp [outerPhaseShift]
  have heq (z : ℝ × Transverse) (hz : z.1 ∈ Icc a c.xc) :
      c.operator (j z.2) z.1 0 = joinedModalTrace s m Y g z.1 z.2.1 z.2.2 := by
    rw [he z.1 hz z.2, hzero, add_zero, joinedModalTrace]
  refine ⟨(continuousOn_joinedModalTrace s hY hg).congr (fun z hz => heq z hz.1), ?_⟩
  refine (integral_congr_ae ((joined_strip_ae_mem a c.xc (joinedAngularArea R)).mono
    (fun z hz => congrArg (fun u => ρ z.2.2 * u ^ 2) (heq z (Ioc_subset_Icc_self hz))))).trans ?_
  exact integral_joined_shell_modal_source s a c.xc R m Y g ρ hρ


/-- Comparing a physical energy integral against a density between one half
and one is uniform in the density and in the radial and angular scales. -/
theorem joined_ball_energy_integral_weight_comparison {ι : Type*} (s : Finset ι)
    {R S : ℝ} {m : ι → ℤ × ℤ} {Y : ι → Space → ℝ} {P J V : ι → ℝ → ℂ}
    (hY : ∀ i ∈ s, ContDiff ℝ ∞ (Y i))
    (hP : ∀ i ∈ s, ContinuousOn (P i) (Icc 0 R))
    (hJ : ∀ i ∈ s, ContinuousOn (J i) (Icc 0 R))
    (hV : ∀ i ∈ s, ContinuousOn (V i) (Icc 0 R))
    {w : ℝ × UnitSphere → ℝ} (hw : ContinuousOn w (Icc 0 R ×ˢ univ))
    (hwrange : ∀ x ∈ Icc 0 R, ∀ y, w (x, y) ∈ Icc (1 / 2 : ℝ) 1) :
    let μ := (volume.restrict (Ioc 0 R)).prod (joinedAngularArea S • outerTransverseMeasure)
    let E := fun z => joinedBallModalEnergyDensity s m Y P J V z / S ^ 2
    (∫ z, w (z.1, z.2.2) * E z ∂μ) ≤ ∫ z, E z ∂μ ∧
    (∫ z, E z ∂μ) ≤ 2 * (∫ z, w (z.1, z.2.2) * E z ∂μ) := by
  intro μ E
  have hE : ContinuousOn E (Icc 0 R ×ˢ univ) :=
    (continuousOn_joinedBallModalEnergyDensity s hY hP hJ hV).div_const _
  have hE₀ (z : ℝ × Transverse) : 0 ≤ E z := by
    dsimp only [E, joinedBallModalEnergyDensity]
    positivity
  have hwc : ContinuousOn (fun z : ℝ × Transverse => w (z.1, z.2.2)) (Icc 0 R ×ˢ univ) :=
    hw.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)).continuousOn
      (fun _ (hz : _ ∈ Icc 0 R ×ˢ univ) => ⟨hz.1, mem_univ _⟩)
  have hi := joined_compact_strip_integrable (joinedAngularArea S) hE
  have hwi := joined_compact_strip_integrable (joinedAngularArea S) (hwc.mul hE)
  have hae := joined_strip_ae_mem 0 R (joinedAngularArea S)
  refine ⟨integral_mono_ae hwi hi (hae.mono fun z hz =>
    mul_le_of_le_one_left (hE₀ z) (hwrange z.1 (Ioc_subset_Icc_self hz) z.2.2).2), ?_⟩
  rw [← integral_const_mul]
  apply integral_mono_ae hi (hwi.const_mul 2)
  filter_upwards [hae] with z hz
  calc
    E z = 2 * ((1 / 2) * E z) := by ring
    _ ≤ 2 * (w (z.1, z.2.2) * E z) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (hwrange z.1 (Ioc_subset_Icc_self hz) z.2.2).1 (hE₀ z))
        zero_le_two


/-- The localized physical shell norm of any continuous energy slot is
bounded by the unweighted slot norm. The unweighted norm is bounded in
turn by the localized norm times the square root of two. -/
theorem joined_shell_slot_norm_comparison {a b R : ℝ}
    {q : ℝ × Transverse → ℝ} (hq : ContinuousOn q (Icc a b ×ˢ univ))
    (ρ : C(UnitSphere, ℝ)) (hρ : ∀ y, ρ y ∈ Icc (1 / 2 : ℝ) 1) :
    let n := √(∫ z, ρ z.2.2 * q z ^ 2
      ∂((volume.restrict (Ioc a b)).prod (joinedAngularArea R • outerTransverseMeasure)))
    n ≤ joinedShellL2Norm a b R q ∧ joinedShellL2Norm a b R q ≤ √2 * n := by
  intro n
  obtain ⟨h₁, h₂⟩ := joined_shell_integral_weight_comparison hq ρ hρ
  refine ⟨Real.sqrt_le_sqrt h₁, ?_⟩
  exact (Real.sqrt_le_sqrt h₂).trans_eq (Real.sqrt_mul zero_le_two _)

/-- Transfer an almost-everywhere modal source identity to the exact
physical integral measured by the ball multiplier. -/
theorem joined_ball_source_integral_congr {μ : Measure (ℝ × Transverse)}
    {source modal density : ℝ × Transverse → ℝ}
    (he : source =ᵐ[μ] modal) (hm : AEMeasurable modal μ)
    (hi : Integrable (fun z => density z * modal z ^ 2) μ) :
    AEMeasurable source μ ∧ Integrable (fun z => density z * source z ^ 2) μ ∧
      (∫ z, density z * source z ^ 2 ∂μ) = ∫ z, density z * modal z ^ 2 ∂μ := by
  have hw : (fun z => density z * source z ^ 2) =ᵐ[μ]
      fun z => density z * modal z ^ 2 :=
    he.mono fun z hz => congrArg (fun u => density z * u ^ 2) hz
  exact ⟨hm.congr he.symm, hi.congr hw.symm, integral_congr_ae hw⟩


/-- The four physical shell slots of the matched finite sum have the
uniform localized norm bounds. The endpoint extensions are restricted
using the actual modal values and fluxes. -/
theorem joined_shell_modal_energy_norms {ι : Type*} (s : Finset ι)
    {ε α a R K S : ℝ} {v : ℝ → ℝ} {c : OuterCoefficients}
    {m : ι → ℤ × ℤ} {Ω : ℝ × ℝ} {l : ι → ℕ} {Y : ι → Space → ℝ}
    {h g X U : ι → ℝ → ℂ}
    (f : ∀ i, PhysicalJoinedDirichletMode ε α a R K S v c (m i) Ω (l i) (Y i) (h i) (g i))
    (hY : ∀ i ∈ s, ContDiff ℝ ∞ (Y i))
    (hP : ContinuousOn c.P (Icc a c.xc)) (hP₀ : ∀ x ∈ Icc a c.xc, c.P x ≠ 0)
    (hX : ∀ i ∈ s, EqOn (X i) (f i).shellAmplitude (Icc a c.xc))
    (hU : ∀ i ∈ s, EqOn (U i) (fun x => (f i).shellFlux x / (c.P x : ℂ)) (Icc a c.xc))
    (ρ : C(UnitSphere, ℝ)) (hρ : ∀ y, ρ y ∈ Icc (1 / 2 : ℝ) 1) :
    let V := fun i x => Complex.I * ((ε * matchedBallFrequency (m i) Ω ε : ℝ) : ℂ) * X i x
    let j := fun z : Transverse =>
      outerOrbitFields S (ε • ballPhysicalTorusVelocity Ω ε) (joinedModalTrace s m Y X)
        (joinedModalTrace s m Y U) (joinedModalTrace s m Y V) z.1 z.2
    let n := fun q : ℝ × Transverse → ℝ => √(∫ z, ρ z.2.2 * q z ^ 2
      ∂((volume.restrict (Ioc a c.xc)).prod (joinedAngularArea S • outerTransverseMeasure)))
    ∀ q ∈ [fun z : ℝ × Transverse => (j z.2).F z.1 0,
      fun z => (j z.2).U z.1 0, fun z => (j z.2).V z.1 0, fun z => ‖(j z.2).G z.1 0‖],
      n q ≤ joinedShellL2Norm a c.xc S q ∧ joinedShellL2Norm a c.xc S q ≤ √2 * n q := by
  intro V j n q hq
  have hXc (i : ι) (hi : i ∈ s) : ContinuousOn (X i) (Icc a c.xc) :=
    (f i).smoothShell.continuousOn.congr (hX i hi)
  have hUc (i : ι) (hi : i ∈ s) : ContinuousOn (U i) (Icc a c.xc) :=
    ((f i).smoothFlux.continuousOn.div (Complex.continuous_ofReal.comp_continuousOn hP)
      (fun x hx => Complex.ofReal_ne_zero.mpr (hP₀ x hx))).congr (hU i hi)
  obtain ⟨hF, hUs, hVs, hG⟩ := continuousOn_joined_shell_energy_slots (Ω := ε •
    ballPhysicalTorusVelocity Ω ε) (R := S) s hY hXc hUc (V := V)
    (fun i hi => (hXc i hi).const_mul _)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with hq | hq | hq | hq
  · subst q
    exact joined_shell_slot_norm_comparison hF ρ hρ
  · subst q
    exact joined_shell_slot_norm_comparison hUs ρ hρ
  · subst q
    exact joined_shell_slot_norm_comparison hVs ρ hρ
  · subst q
    exact joined_shell_slot_norm_comparison hG.norm ρ hρ

end NLW
