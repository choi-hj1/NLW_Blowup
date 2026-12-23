module

public import NLW.Acoustic.ShiftedMatchedPeriodicCoefficients
import NLW.Radial.JoinedPhysicalNormComparison

/-! # Jacobian identities of the matched polar charts

Theorem 3(i) and Proposition 5.3(i). With unit ball weight, the ball forcing measure is carried by
`matchedBallChart R` onto the periodic energy measure on the ball region, and the shell forcing
measure with unit angular weight is carried by `matchedShellChart R a b S` onto the periodic energy
measure on its complement. These are the hypotheses `hbjac`, `hxjac` of
`exists_orderIndexed_periodicEnergySolvers_of_matchedCoefficients`. The proof is the polar
decomposition of Lebesgue measure on `Space` combined with the radial changes of variables
`lintegral_matchedBallRadialMap` and `lintegral_matchedShellRadialMap`.
-/

public section

open Filter Function MeasureTheory Metric Set
open scoped ENNReal Topology

namespace NLW

/-- Polar decomposition of Lebesgue measure on `Space`: the radial density is
`s ^ 2` against the angular measure `volume.toSphere`. -/
theorem lintegral_space_eq_polar {f : Space → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x = ∫⁻ ω : UnitSphere, ∫⁻ s in Ioi (0 : ℝ),
      f (s • (ω : Space)) * ENNReal.ofReal (s ^ 2) ∂volume ∂(volume : Measure Space).toSphere := by
  have hs : MeasurableSet ({0}ᶜ : Set Space) := (measurableSet_singleton 0).compl
  have hae : ∀ᵐ x ∂(volume : Measure Space), x ∈ ({0}ᶜ : Set Space) :=
    compl_mem_ae_iff.mpr (measure_singleton 0)
  have hdim : Module.finrank ℝ Space - 1 = 2 := by
    simp
  let F : UnitSphere × Ioi (0 : ℝ) → ℝ≥0∞ := fun q ↦ f (q.2.val • q.1.val)
  have hF : Measurable F :=
    hf.comp ((measurable_subtypeVal.comp measurable_snd).smul
      (measurable_subtypeVal.comp measurable_fst))
  have hpres := Measure.measurePreserving_homeomorphUnitSphereProd (volume : Measure Space)
  rw [hdim] at hpres
  calc ∫⁻ x, f x = ∫⁻ x in ({0}ᶜ : Set Space), f x := by
        rw [Measure.restrict_eq_self_of_ae_mem hae]
    _ = ∫⁻ x : ({0}ᶜ : Set Space), f x ∂((volume : Measure Space).comap Subtype.val) :=
        (lintegral_subtype_comap hs f).symm
    _ = ∫⁻ x : ({0}ᶜ : Set Space), F (homeomorphUnitSphereProd Space x)
          ∂((volume : Measure Space).comap Subtype.val) := by
        refine lintegral_congr fun x ↦ ?_
        have hx : ‖(x : Space)‖ ≠ 0 := norm_ne_zero_iff.mpr x.property
        simp only [F, homeomorphUnitSphereProd_apply_fst_coe,
          homeomorphUnitSphereProd_apply_snd_coe, smul_smul, mul_inv_cancel₀ hx, one_smul]
    _ = ∫⁻ q, F q ∂((volume : Measure Space).toSphere.prod (Measure.volumeIoiPow 2)) :=
        hpres.lintegral_comp_emb (Homeomorph.measurableEmbedding _) F
    _ = ∫⁻ ω, ∫⁻ r, F (ω, r) ∂(Measure.volumeIoiPow 2) ∂(volume : Measure Space).toSphere :=
        lintegral_prod F hF.aemeasurable
    _ = _ := by
        refine lintegral_congr fun ω ↦ ?_
        have hFω : Measurable fun r : Ioi (0 : ℝ) ↦ F (ω, r) := hF.comp measurable_prodMk_left
        have hd : Measurable fun r : Ioi (0 : ℝ) ↦ ENNReal.ofReal (r.val ^ 2) := by fun_prop
        rw [Measure.volumeIoiPow, lintegral_withDensity_eq_lintegral_mul _ hd hFω,
          ← lintegral_subtype_comap measurableSet_Ioi]
        refine lintegral_congr fun r ↦ ?_
        simp only [Pi.mul_apply, F]
        exact mul_comm _ _

/-- A radial integrand vanishing off `[c, d]` integrates over `(0, ∞)` as over
`(c, d)`. -/
theorem setLIntegral_Ioi_zero_eq_Ioo {g : ℝ → ℝ≥0∞} {c d : ℝ} (hc : 0 ≤ c)
    (hg : ∀ s, 0 < s → s ∉ Icc c d → g s = 0) :
    ∫⁻ s in Ioi (0 : ℝ), g s = ∫⁻ s in Ioo c d, g s := by
  have hnull : ∀ᵐ s ∂(volume : Measure ℝ), s ∉ ({c, d} : Set ℝ) :=
    compl_mem_ae_iff.mpr ((toFinite _).measure_zero _)
  calc ∫⁻ s in Ioi (0 : ℝ), g s = ∫⁻ s in Ioi (0 : ℝ), (Ioo c d).indicator g s := by
        refine lintegral_congr_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi, ae_restrict_of_ae hnull]
          with s hs0 hs
        by_cases hm : s ∈ Ioo c d
        · rw [indicator_of_mem hm]
        · rw [indicator_of_notMem hm]
          refine hg s hs0 fun (hcd : s ∈ Icc c d) ↦
            hm ⟨lt_of_le_of_ne hcd.1 ?_, lt_of_le_of_ne hcd.2 ?_⟩
          · exact fun h ↦ hs (Or.inl h.symm)
          · exact fun h ↦ hs (Or.inr (mem_singleton_iff.mpr h))
    _ = ∫⁻ s in Ioo c d, g s := by
        rw [lintegral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
          inter_eq_left.mpr fun s (hs : s ∈ Ioo c d) ↦ (lt_of_le_of_lt hc hs.1 : s ∈ Ioi 0)]

/-- Integrating a function of the angle against `sphereProb` with the total
angular area as a factor gives the integral against `volume.toSphere`. -/
theorem lintegral_toSphere_univ_mul_sphereProb (h : UnitSphere → ℝ≥0∞) :
    ∫⁻ ω, (volume : Measure Space).toSphere univ * h ω ∂sphereProb =
      ∫⁻ ω, h ω ∂(volume : Measure Space).toSphere := by
  have h0 : (volume : Measure Space).toSphere univ ≠ 0 := fun h ↦
    Measure.toSphere_ne_zero volume (Measure.measure_univ_eq_zero.mp h)
  rw [sphereProb, lintegral_smul_measure, lintegral_const_mul' _ _ (measure_ne_top _ _),
    smul_eq_mul, ← mul_assoc, ENNReal.inv_mul_cancel h0 (measure_ne_top _ _), one_mul]

/-- The norm of a positive multiple of a unit direction. -/
theorem norm_smul_unitSphere {s : ℝ} (hs : 0 ≤ s) (ω : UnitSphere) : ‖s • (ω : Space)‖ = s := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs, norm_eq_of_mem_sphere ω, mul_one]

/-- Theorem 3(i). In polar coordinates, the periodic energy measure of a set whose points inside the
solver ball have radii in `[c, d]`, with `d ≤ R₀`, is the radial integral over `(c, d)`. -/
theorem periodicEnergyMeasure_apply_eq_polar {R₀ c d : ℝ} (hc : 0 ≤ c) (hdR : d ≤ R₀)
    {A : Set (OuterTorus × Space)} (hA : MeasurableSet A)
    (hAr : ∀ z ∈ A, ‖z.2‖ ≤ R₀ → ‖z.2‖ ∈ Icc c d) :
    periodicEnergyMeasure R₀ A = ∫⁻ θ, ∫⁻ ω : UnitSphere, ∫⁻ s in Ioo c d,
      A.indicator 1 (θ, s • (ω : Space)) * ENNReal.ofReal (s ^ 2) ∂volume
        ∂(volume : Measure Space).toSphere ∂outerTorusMeasure := by
  rw [periodicEnergyMeasure, Measure.prod_apply hA]
  refine lintegral_congr fun θ ↦ ?_
  have hAθ : MeasurableSet (Prod.mk θ ⁻¹' A) := measurable_prodMk_left hA
  have hB : MeasurableSet (Prod.mk θ ⁻¹' A ∩ closedBall (0 : Space) R₀) :=
    hAθ.inter measurableSet_closedBall
  rw [Measure.restrict_apply hAθ, ← lintegral_indicator_one hB,
    lintegral_space_eq_polar (measurable_one.indicator hB)]
  refine lintegral_congr fun ω ↦ ?_
  rw [setLIntegral_Ioi_zero_eq_Ioo hc]
  · refine setLIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    have hs0 : 0 ≤ s := hc.trans hs.1.le
    have hball : s • (ω : Space) ∈ closedBall (0 : Space) R₀ := by
      rw [mem_closedBall_zero_iff, norm_smul_unitSphere hs0]
      exact hs.2.le.trans hdR
    by_cases hm : (θ, s • (ω : Space)) ∈ A
    · rw [indicator_of_mem (show s • (ω : Space) ∈ Prod.mk θ ⁻¹' A ∩ closedBall 0 R₀ from
        ⟨hm, hball⟩), indicator_of_mem hm, Pi.one_apply, Pi.one_apply]
    · rw [indicator_of_notMem (show s • (ω : Space) ∉ Prod.mk θ ⁻¹' A ∩ closedBall 0 R₀ from
        fun h ↦ hm h.1), indicator_of_notMem hm]
  · intro s hs0 hsn
    rw [indicator_of_notMem, zero_mul]
    rintro ⟨hm, hball⟩
    rw [mem_closedBall_zero_iff, norm_smul_unitSphere hs0.le] at hball
    have := hAr _ hm
    simp only [norm_smul_unitSphere hs0.le] at this
    exact hsn (this hball)

/-- Theorem 3(i). The unit-weight ball forcing measure of a chart preimage, in polar coordinates of
the matched ball of radius `matchedBallSeamRadius R`. -/
theorem ballForcingMeasure_one_preimage_matchedBallChart {R : ℝ} (hR : 0 < R)
    {A : Set (OuterTorus × Space)} (hA : MeasurableSet A) :
    ballForcingMeasure R 1 (matchedBallChart R ⁻¹' A) =
      ∫⁻ θ, ∫⁻ ω : UnitSphere, ∫⁻ s in Ioo 0 (matchedBallSeamRadius R),
        A.indicator 1 (θ, s • (ω : Space)) * ENNReal.ofReal (s ^ 2) ∂volume
          ∂(volume : Measure Space).toSphere ∂outerTorusMeasure := by
  have hind : Measurable (A.indicator (1 : OuterTorus × Space → ℝ≥0∞)) :=
    measurable_one.indicator hA
  obtain ⟨Φ, hΦdef⟩ : ∃ Φ : ℝ → OuterTorus → UnitSphere → ℝ≥0∞, ∀ r θ ω, Φ r θ ω =
      ENNReal.ofReal (Real.sinh r ^ 2) *
        A.indicator 1 (θ, matchedBallRadialMap r • (ω : Space)) := ⟨_, fun _ _ _ ↦ rfl⟩
  have hΦ : Measurable fun q : (ℝ × OuterTorus) × UnitSphere ↦ Φ q.1.1 q.1.2 q.2 := by
    simp only [hΦdef]
    refine Measurable.mul (by fun_prop) (hind.comp ?_)
    exact (measurable_snd.comp measurable_fst).prodMk
      ((continuous_matchedBallRadialMap.measurable.comp (measurable_fst.comp measurable_fst)).smul
        (measurable_subtypeVal.comp measurable_snd))
  have hpre : MeasurableSet (matchedBallChart R ⁻¹' A) := measurable_matchedBallChart R hA
  have hΦ' : Measurable fun q : (Icc (0 : ℝ) R × OuterTorus) × UnitSphere ↦
      Φ q.1.1 q.1.2 q.2 := by
    have hmap : Measurable fun q : (Icc (0 : ℝ) R × OuterTorus) × UnitSphere ↦
        (((q.1.1 : ℝ), q.1.2), q.2) :=
      ((measurable_subtypeVal.comp (measurable_fst.comp measurable_fst)).prodMk
        (measurable_snd.comp measurable_fst)).prodMk measurable_snd
    exact hΦ.comp hmap
  calc ballForcingMeasure R 1 (matchedBallChart R ⁻¹' A)
      = ∫⁻ q : (Icc (0 : ℝ) R × OuterTorus) × UnitSphere,
          (volume : Measure Space).toSphere univ * Φ q.1.1 q.1.2 q.2
            ∂((((volume : Measure ℝ).comap (Subtype.val : Icc 0 R → ℝ)).prod
              outerTorusMeasure).prod sphereProb) := by
        rw [ballForcingMeasure_eq_withDensity, withDensity_apply _ hpre,
          ← lintegral_indicator hpre]
        refine lintegral_congr fun q ↦ ?_
        by_cases hq : q ∈ matchedBallChart R ⁻¹' A
        · rw [indicator_of_mem hq]
          have hq' : (q.1.2, matchedBallRadialMap q.1.1 • (q.2 : Space)) ∈ A := hq
          simp only [hΦdef, indicator_of_mem hq', FunLike.coe_one, one_mul,
            Pi.one_apply, mul_one]
        · rw [indicator_of_notMem hq]
          have hq' : (q.1.2, matchedBallRadialMap q.1.1 • (q.2 : Space)) ∉ A := hq
          simp only [hΦdef, indicator_of_notMem hq', mul_zero]
    _ = ∫⁻ p : Icc (0 : ℝ) R × OuterTorus, ∫⁻ ω, Φ p.1 p.2 ω ∂(volume : Measure Space).toSphere
            ∂(((volume : Measure ℝ).comap (Subtype.val : Icc 0 R → ℝ)).prod outerTorusMeasure) := by
        have hm : Measurable fun q : (Icc (0 : ℝ) R × OuterTorus) × UnitSphere ↦
            (volume : Measure Space).toSphere univ * Φ q.1.1 q.1.2 q.2 := hΦ'.const_mul _
        rw [lintegral_prod _ hm.aemeasurable]
        exact lintegral_congr fun p ↦ lintegral_toSphere_univ_mul_sphereProb _
    _ = ∫⁻ r in Icc (0 : ℝ) R, ∫⁻ θ, ∫⁻ ω, Φ r θ ω ∂(volume : Measure Space).toSphere
            ∂outerTorusMeasure := by
        rw [lintegral_prod _ (hΦ'.lintegral_prod_right'.aemeasurable)]
        exact lintegral_subtype_comap measurableSet_Icc
          (fun r ↦ ∫⁻ θ, ∫⁻ ω, Φ r θ ω ∂(volume : Measure Space).toSphere ∂outerTorusMeasure)
    _ = ∫⁻ r in Ioo (0 : ℝ) R, ∫⁻ θ, ∫⁻ ω, Φ r θ ω ∂(volume : Measure Space).toSphere
            ∂outerTorusMeasure :=
        setLIntegral_congr Ioo_ae_eq_Icc.symm
    _ = ∫⁻ θ, ∫⁻ r in Ioo (0 : ℝ) R, ∫⁻ ω, Φ r θ ω ∂(volume : Measure Space).toSphere
            ∂volume ∂outerTorusMeasure :=
        lintegral_lintegral_swap
          ((hΦ.lintegral_prod_right'.comp measurable_id).aemeasurable)
    _ = _ := by
        refine lintegral_congr fun θ ↦ ?_
        have hθ : Measurable fun q : ℝ × UnitSphere ↦ Φ q.1 θ q.2 :=
          hΦ.comp ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)
        rw [lintegral_lintegral_swap hθ.aemeasurable]
        refine lintegral_congr fun ω ↦ ?_
        rw [lintegral_matchedBallRadialMap hR]
        exact setLIntegral_congr_fun measurableSet_Ioo fun r _ ↦ by rw [hΦdef, mul_comm]

/-- Theorem 3(i). The unit-weight shell forcing measure of a chart preimage, in polar coordinates of
the matched shell between `matchedBallSeamRadius R` and `matchedShellOuterRadius R a b S`. -/
theorem shellForcingMeasure_one_preimage_matchedShellChart {R a b S : ℝ} (hR : 0 ≤ R)
    (hab : a < b) (hS : S ≠ 0) {A : Set (OuterTorus × Space)} (hA : MeasurableSet A) :
    shellForcingMeasure a b S 1 (matchedShellChart R a b S ⁻¹' A) =
      ∫⁻ θ, ∫⁻ ω : UnitSphere,
        ∫⁻ s in Ioo (matchedBallSeamRadius R) (matchedShellOuterRadius R a b S),
          A.indicator 1 (θ, s • (ω : Space)) * ENNReal.ofReal (s ^ 2) ∂volume
            ∂(volume : Measure Space).toSphere ∂outerTorusMeasure := by
  have hind : Measurable (A.indicator (1 : OuterTorus × Space → ℝ≥0∞)) :=
    measurable_one.indicator hA
  let ρ : ℝ → ℝ := fun x ↦ if a < x then matchedShellRadialMap R a S x
    else matchedBallSeamRadius R + 1
  have hρ : Measurable ρ :=
    Measurable.ite measurableSet_Ioi (continuous_matchedShellRadialMap R a S).measurable
      measurable_const
  obtain ⟨Φ, hΦdef⟩ : ∃ Φ : ℝ → OuterTorus → UnitSphere → ℝ≥0∞, ∀ x θ ω, Φ x θ ω =
      ENNReal.ofReal (S ^ 2) * A.indicator 1 (θ, ρ x • (ω : Space)) := ⟨_, fun _ _ _ ↦ rfl⟩
  have hΦ : Measurable fun q : (ℝ × OuterTorus) × UnitSphere ↦ Φ q.1.1 q.1.2 q.2 := by
    simp only [hΦdef]
    refine measurable_const.mul (hind.comp ?_)
    exact (measurable_snd.comp measurable_fst).prodMk
      ((hρ.comp (measurable_fst.comp measurable_fst)).smul
        (measurable_subtypeVal.comp measurable_snd))
  have hpre : MeasurableSet (matchedShellChart R a b S ⁻¹' A) :=
    measurable_matchedShellChart R a b S hA
  have hΦ' : Measurable fun q : (Icc a b × OuterTorus) × UnitSphere ↦
      Φ q.1.1 q.1.2 q.2 := by
    have hmap : Measurable fun q : (Icc a b × OuterTorus) × UnitSphere ↦
        (((q.1.1 : ℝ), q.1.2), q.2) :=
      ((measurable_subtypeVal.comp (measurable_fst.comp measurable_fst)).prodMk
        (measurable_snd.comp measurable_fst)).prodMk measurable_snd
    exact hΦ.comp hmap
  have hchart (q : ShellForcingDomain a b) :
      matchedShellChart R a b S q = (q.1.2, ρ q.1.1 • (q.2 : Space)) := by
    unfold matchedShellChart
    by_cases h : a < (q.1.1 : ℝ) <;> simp [ρ, h]
  calc shellForcingMeasure a b S 1 (matchedShellChart R a b S ⁻¹' A)
      = ∫⁻ q : (Icc a b × OuterTorus) × UnitSphere,
          (volume : Measure Space).toSphere univ * Φ q.1.1 q.1.2 q.2
            ∂((((volume : Measure ℝ).comap (Subtype.val : Icc a b → ℝ)).prod
              outerTorusMeasure).prod sphereProb) := by
        rw [shellForcingMeasure_eq_withDensity, withDensity_apply _ hpre,
          ← lintegral_indicator hpre]
        refine lintegral_congr fun q ↦ ?_
        by_cases hq : q ∈ matchedShellChart R a b S ⁻¹' A
        · rw [indicator_of_mem hq]
          have hq' : (q.1.2, ρ q.1.1 • (q.2 : Space)) ∈ A := by
            rw [← hchart]
            exact hq
          simp only [hΦdef, indicator_of_mem hq', FunLike.coe_one, one_mul,
            Pi.one_apply, mul_one]
        · rw [indicator_of_notMem hq]
          have hq' : (q.1.2, ρ q.1.1 • (q.2 : Space)) ∉ A := by
            rw [← hchart]
            exact hq
          simp only [hΦdef, indicator_of_notMem hq', mul_zero]
    _ = ∫⁻ p : Icc a b × OuterTorus, ∫⁻ ω, Φ p.1 p.2 ω ∂(volume : Measure Space).toSphere
            ∂(((volume : Measure ℝ).comap (Subtype.val : Icc a b → ℝ)).prod outerTorusMeasure) := by
        have hm : Measurable fun q : (Icc a b × OuterTorus) × UnitSphere ↦
            (volume : Measure Space).toSphere univ * Φ q.1.1 q.1.2 q.2 := hΦ'.const_mul _
        rw [lintegral_prod _ hm.aemeasurable]
        exact lintegral_congr fun p ↦ lintegral_toSphere_univ_mul_sphereProb _
    _ = ∫⁻ x in Icc a b, ∫⁻ θ, ∫⁻ ω, Φ x θ ω ∂(volume : Measure Space).toSphere
            ∂outerTorusMeasure := by
        rw [lintegral_prod _ (hΦ'.lintegral_prod_right'.aemeasurable)]
        exact lintegral_subtype_comap measurableSet_Icc
          (fun x ↦ ∫⁻ θ, ∫⁻ ω, Φ x θ ω ∂(volume : Measure Space).toSphere ∂outerTorusMeasure)
    _ = ∫⁻ x in Ioo a b, ∫⁻ θ, ∫⁻ ω, Φ x θ ω ∂(volume : Measure Space).toSphere
            ∂outerTorusMeasure :=
        setLIntegral_congr Ioo_ae_eq_Icc.symm
    _ = ∫⁻ θ, ∫⁻ x in Ioo a b, ∫⁻ ω, Φ x θ ω ∂(volume : Measure Space).toSphere
            ∂volume ∂outerTorusMeasure :=
        lintegral_lintegral_swap
          ((hΦ.lintegral_prod_right'.comp measurable_id).aemeasurable)
    _ = _ := by
        refine lintegral_congr fun θ ↦ ?_
        have hθ : Measurable fun q : ℝ × UnitSphere ↦ Φ q.1 θ q.2 :=
          hΦ.comp ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)
        rw [lintegral_lintegral_swap hθ.aemeasurable]
        refine lintegral_congr fun ω ↦ ?_
        rw [lintegral_matchedShellRadialMap hR hab hS]
        refine setLIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
        simp only [hΦdef, ρ, hx.1, ↓reduceIte]
        exact mul_comm _ _

/-- Theorem 3(i): the ball Jacobian identity `hbjac` of
`exists_orderIndexed_periodicEnergySolvers_of_matchedCoefficients` for the unit ball weight. -/
theorem matchedBallChart_jacobian {R a b S : ℝ} (hR : 0 < R) (hab : a < b) (hS : S ≠ 0) :
    ∀ A, MeasurableSet A → A ⊆ matchedBallRegion R →
      ballForcingMeasure R 1 (matchedBallChart R ⁻¹' A) =
        periodicEnergyMeasure (matchedShellOuterRadius R a b S) A := by
  intro A hA hAsub
  have hseam : matchedBallSeamRadius R ≤ matchedShellOuterRadius R a b S :=
    (matchedShellRadialMap_seam_lt hR.le hS hab).le
  rw [ballForcingMeasure_one_preimage_matchedBallChart hR hA,
    periodicEnergyMeasure_apply_eq_polar le_rfl hseam hA
      fun z hz _ ↦ ⟨norm_nonneg _, hAsub hz⟩]

/-- Theorem 3(i): the shell Jacobian identity `hxjac` of
`exists_orderIndexed_periodicEnergySolvers_of_matchedCoefficients` for the unit angular weight. -/
theorem matchedShellChart_jacobian {R a b S : ℝ} (hR : 0 ≤ R) (hab : a < b) (hS : S ≠ 0) :
    ∀ A, MeasurableSet A → A ⊆ (matchedBallRegion R)ᶜ →
      shellForcingMeasure a b S 1 (matchedShellChart R a b S ⁻¹' A) =
        periodicEnergyMeasure (matchedShellOuterRadius R a b S) A := by
  intro A hA hAsub
  rw [shellForcingMeasure_one_preimage_matchedShellChart hR hab hS hA,
    periodicEnergyMeasure_apply_eq_polar (matchedBallRadialMap_nonneg hR) le_rfl hA
      fun z hz hzR ↦ ⟨(not_le.mp (hAsub hz)).le, hzR⟩, matchedBallSeamRadius]

end NLW
