module

public import NLW.Acoustic.ShiftedCloseWordsLimit
public import NLW.Acoustic.ShiftedCloseTransfer
import all NLW.Acoustic.ShiftedPointwiseEquation
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Function.L2Space

/-! # Chart words of a weak limit in the periodic energy space

Section 5.6 (removal of the smoothing) and Section 6.5, Theorem 3(i). A weakly convergent family in
`L²` of the periodic energy domain is read on a unit angle box of the covering cylinder and in the
Euclidean coordinates of `conditionalBlowupSlowEquiv`. Tests supported in the box become square
integrable tests on the energy domain, so the limit satisfies the hypothesis of
`exists_localWords_of_testLimit`.
-/

public section

open Filter Function MeasureTheory Metric Set TemperedDistribution LineDeriv
open scoped ContDiff ENNReal InnerProductSpace Topology SchwartzMap LineDeriv

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Slow" => Angles × Space
local notation "Domain" => OuterTorus × Space
local notation "Coord" => EuclideanSpace ℝ (Fin 5)

local instance shiftedCloseWordsPeriodicHaar : (volume : Measure Slow).IsAddHaarMeasure := by
  change (((volume : Measure ℝ).prod (volume : Measure ℝ)).prod
    (volume : Measure Space)).IsAddHaarMeasure
  infer_instance

/-- On the preimage of a unit angle box, the covering projection in Euclidean
coordinates carries Lebesgue measure to a finite multiple of the measure of the
periodic energy domain. -/
private theorem exists_measurePreserving_coordBox (a : Angles) (R : ℝ) :
    ∃ c : ℝ≥0∞, c ≠ (⊤ : ℝ≥0∞) ∧ MeasurePreserving
      (fun y : Coord ↦ periodicEnergyCover (conditionalBlowupSlowEquiv y))
      (volume.restrict (conditionalBlowupSlowEquiv ⁻¹' energyBox a R))
      (c • periodicEnergyMeasure R) := by
  let e := conditionalBlowupSlowEquiv
  let instShiftedCloseWordsMap : ((volume : Measure Coord).map e).IsAddHaarMeasure :=
    e.isAddHaarMeasure_map volume
  let c : ℝ≥0∞ := (((volume : Measure Coord).map e).addHaarScalarFactor
    (volume : Measure Slow) : NNReal)
  have hc : c ≠ (⊤ : ℝ≥0∞) := ENNReal.coe_ne_top
  have he : (volume : Measure Coord).map e = c • (volume : Measure Slow) :=
    Measure.isAddLeftInvariant_eq_smul _ _
  have hm : MeasurableSet (energyBox a R) :=
    (measurableSet_Ioo.prod measurableSet_Ioo).prod measurableSet_closedBall
  have h₁ : MeasurePreserving e (volume : Measure Coord) (c • (volume : Measure Slow)) :=
    ⟨e.continuous.measurable, he⟩
  have h₂ := h₁.restrict_preimage hm
  rw [Measure.restrict_smul] at h₂
  have h₃ := measurePreserving_energyBox a R
  have h₄ : MeasurePreserving periodicEnergyCover (c • volume.restrict (energyBox a R))
      (c • periodicEnergyMeasure R) :=
    ⟨h₃.measurable, by
      rw [Measure.map_smul, h₃.map_eq]
      exact h₃.measurable.aemeasurable⟩
  exact ⟨c, hc, h₄.comp h₂⟩

/-- A test on the coordinate box, moved to the periodic energy domain. -/
private noncomputable def coordTest (a : Angles) (φ : Coord → ℂ) (z : Domain) : ℂ :=
  φ (conditionalBlowupSlowEquiv.symm ((circleRep a.1 z.1.1, circleRep a.2 z.1.2), z.2))

private theorem coordTest_cover (a : Angles) (φ : Coord → ℂ) {y : Coord}
    (hy : (conditionalBlowupSlowEquiv y).1 ∈ angleBox a) :
    coordTest a φ (periodicEnergyCover (conditionalBlowupSlowEquiv y)) = φ y := by
  unfold coordTest periodicEnergyCover
  rw [circleRep_coe (Ioo_subset_Ico_self hy.1), circleRep_coe (Ioo_subset_Ico_self hy.2)]
  exact congrArg φ (conditionalBlowupSlowEquiv.symm_apply_apply y)

private theorem measurable_coordTest (a : Angles) {φ : Coord → ℂ} (hφ : Continuous φ) :
    Measurable (coordTest a φ) := by
  have h (c : ℝ) : Measurable (circleRep c) :=
    measurable_subtypeVal.comp (AddCircle.measurableEquivIco 1 c).measurable
  exact (hφ.comp conditionalBlowupSlowEquiv.symm.continuous).measurable.comp
    ((((h a.1).comp (measurable_fst.comp measurable_fst)).prodMk
      ((h a.2).comp (measurable_snd.comp measurable_fst))).prodMk measurable_snd)

/-- Weak `L²` convergence on the periodic energy domain gives convergence
against compact smooth tests in one coordinate box. -/
private theorem tendsto_integral_coordBox {ι : Type*} {l : Filter ι} (a : Angles) {R : ℝ}
    (U : ι → Lp ℝ 2 (periodicEnergyMeasure R)) (u : Lp ℝ 2 (periodicEnergyMeasure R))
    (hU : ∀ s : Lp ℝ 2 (periodicEnergyMeasure R),
      Tendsto (fun j ↦ ⟪s, U j⟫_ℝ) l (𝓝 ⟪s, u⟫_ℝ))
    {φ : Coord → ℂ} (hφ : Continuous φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ conditionalBlowupSlowEquiv ⁻¹' openBox a R) :
    Tendsto (fun j ↦ ∫ y, φ y *
        ((U j (periodicEnergyCover (conditionalBlowupSlowEquiv y)) : ℝ) : ℂ)) l
      (𝓝 (∫ y, φ y * ((u (periodicEnergyCover (conditionalBlowupSlowEquiv y)) : ℝ) : ℂ))) := by
  obtain ⟨c, hc', hT⟩ := exists_measurePreserving_coordBox a R
  obtain ⟨C, hC⟩ := hφ.bounded_above_of_compact_support hc
  let μ := periodicEnergyMeasure R
  let Φ := coordTest a φ
  have hΦm : Measurable Φ := measurable_coordTest a hφ
  have hre : MemLp (fun z ↦ (Φ z).re) 2 μ :=
    MemLp.of_bound (Complex.measurable_re.comp hΦm).aestronglyMeasurable C
      (ae_of_all _ fun z ↦ (Complex.abs_re_le_norm _).trans (hC _))
  have him : MemLp (fun z ↦ (Φ z).im) 2 μ :=
    MemLp.of_bound (Complex.measurable_im.comp hΦm).aestronglyMeasurable C
      (ae_of_all _ fun z ↦ (Complex.abs_im_le_norm _).trans (hC _))
  have key (f : Lp ℝ 2 μ) :
      (∫ y, φ y * ((f (periodicEnergyCover (conditionalBlowupSlowEquiv y)) : ℝ) : ℂ)) =
        c.toReal • (((⟪hre.toLp _, f⟫_ℝ : ℝ) : ℂ) + ((⟪him.toLp _, f⟫_ℝ : ℝ) : ℂ) * Complex.I) := by
    have hsub : support (fun y ↦ φ y *
        ((f (periodicEnergyCover (conditionalBlowupSlowEquiv y)) : ℝ) : ℂ)) ⊆
        conditionalBlowupSlowEquiv ⁻¹' energyBox a R := fun y hy ↦
      (prod_mono subset_rfl ball_subset_closedBall)
        (hs (subset_tsupport φ (left_ne_zero_of_mul hy)))
    have hm : MeasurableSet (conditionalBlowupSlowEquiv ⁻¹' energyBox a R) :=
      ((measurableSet_Ioo.prod measurableSet_Ioo).prod measurableSet_closedBall).preimage
        conditionalBlowupSlowEquiv.continuous.measurable
    have hF : AEStronglyMeasurable (fun z ↦ Φ z * ((f z : ℝ) : ℂ)) (c • μ) :=
      (hΦm.aestronglyMeasurable.mul
        (Complex.continuous_ofReal.comp_aestronglyMeasurable (Lp.aestronglyMeasurable f))).smul_measure c
    have hri : Integrable (fun z ↦ (Φ z).re * f z) μ := hre.integrable_mul (Lp.memLp f)
    have hii : Integrable (fun z ↦ (Φ z).im * f z) μ := him.integrable_mul (Lp.memLp f)
    have hinner (h : Domain → ℝ) (hh : MemLp h 2 μ) :
        ⟪hh.toLp _, f⟫_ℝ = ∫ z, h z * f z ∂μ := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hh.coeFn_toLp] with z hz
      rw [hz, Real.inner_apply]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun y hy ↦ notMem_support.mp fun h ↦ hy (hsub h)),
      setIntegral_congr_fun hm (g := fun y ↦
        (fun z ↦ Φ z * ((f z : ℝ) : ℂ)) (periodicEnergyCover (conditionalBlowupSlowEquiv y)))
        (fun y hy ↦ by
          change _ = coordTest a φ _ * _
          rw [coordTest_cover a φ hy.1])]
    have hmap := integral_map (f := fun z ↦ Φ z * ((f z : ℝ) : ℂ))
      hT.measurable.aemeasurable (by rw [hT.map_eq]; exact hF)
    refine hmap.symm.trans ?_
    rw [hT.map_eq, integral_smul_measure, hinner _ hre, hinner _ him, ← integral_complex_ofReal,
      ← integral_complex_ofReal, ← integral_mul_const,
      ← integral_add hri.ofReal (hii.ofReal.mul_const _)]
    congr 1
    apply integral_congr_ae
    filter_upwards with z
    conv_lhs => rw [← Complex.re_add_im (Φ z)]
    push_cast
    ring
  simp only [key]
  exact (((Complex.continuous_ofReal.tendsto _).comp (hU _)).add
    (((Complex.continuous_ofReal.tendsto _).comp (hU _)).mul_const _)).const_smul _

/-- **Words of a weak limit on the covering chart** (Section 5.6 and Theorem 3(i)). Let `U j`
converge weakly to `u` in `L²` of the periodic energy domain, and let `U j` be represented on the
open set `V` of the covering cylinder by `C^N` functions `g j` whose coordinate derivative words up
to order `N` are bounded in `L²` of compact subsets, uniformly in `j`. Then `u` has, near each point
of `V`, a square integrable localization with all weak words up to order `N` in `L²`. -/
theorem exists_localWords_of_weakLimit_periodic {ι κ : Type*} {l : Filter ι} [l.NeBot]
    (D : Option κ → Coord) {R : ℝ} {V : Set Slow} (hV : IsOpen V)
    (hVR : V ⊆ univ ×ˢ ball (0 : Space) R) {N : ℕ}
    (U : ι → Lp ℝ 2 (periodicEnergyMeasure R)) (u : Lp ℝ 2 (periodicEnergyMeasure R))
    (hU : ∀ s : Lp ℝ 2 (periodicEnergyMeasure R),
      Tendsto (fun j ↦ ⟪s, U j⟫_ℝ) l (𝓝 ⟪s, u⟫_ℝ))
    (g : ι → Slow → ℝ) (hg : ∀ j, ContDiffOn ℝ N (g j) V)
    (hval : ∀ j, (fun z ↦ U j (periodicEnergyCover z)) =ᵐ[volume.restrict V] g j)
    (hb : ∀ K ⊆ conditionalBlowupSlowEquiv ⁻¹' V, IsCompact K →
      ∀ p : List (Option κ), p.length ≤ N → ∃ M : NNReal, ∀ᶠ j in l,
        eLpNorm (shiftedCoefficientWord D p
          (fun y ↦ ((g j (conditionalBlowupSlowEquiv y) : ℝ) : ℂ))) 2 (volume.restrict K) ≤ M)
    {x : Coord} (hx : x ∈ conditionalBlowupSlowEquiv ⁻¹' V) :
    ∃ (V' : Set Coord) (v : Lp ℂ 2 (volume : Measure Coord)), IsOpen V' ∧ x ∈ V' ∧
      V' ⊆ conditionalBlowupSlowEquiv ⁻¹' V ∧
      v =ᵐ[volume.restrict V'] (fun y ↦
        ((u (periodicEnergyCover (conditionalBlowupSlowEquiv y)) : ℝ) : ℂ)) ∧
      ∀ w : List (Option κ), w.length ≤ N →
        MemSobolev 0 2 (shiftedWeakWord D w (v : 𝓢'(Coord, ℂ))) := by
  let e := conditionalBlowupSlowEquiv
  let a : Angles := ((e x).1.1 - 1 / 2, (e x).1.2 - 1 / 2)
  let V₀ : Set Coord := e ⁻¹' (V ∩ openBox a R)
  have hV₀ : IsOpen V₀ := (hV.inter (isOpen_openBox a R)).preimage e.continuous
  have hV₀V : V₀ ⊆ e ⁻¹' V := fun y hy ↦ hy.1
  have hx₀ : x ∈ V₀ := by
    refine ⟨hx, ⟨⟨?_, ?_⟩, (hVR hx).2⟩⟩ <;> constructor <;> dsimp only [a, e] <;> linarith
  have hsm (j : ι) : ContDiffOn ℝ N (fun y ↦ ((g j (e y) : ℝ) : ℂ)) V₀ :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn
      ((hg j).comp e.contDiff.contDiffOn hV₀V)
  have hmem (K : Set Coord) (hK : K ⊆ V₀) :
      MemLp (fun y ↦ ((u (periodicEnergyCover (e y)) : ℝ) : ℂ)) 2 (volume.restrict K) := by
    obtain ⟨c, hc, hT⟩ := exists_measurePreserving_coordBox a R
    have h₁ : MemLp (fun y ↦ u (periodicEnergyCover (e y))) 2
        (volume.restrict (e ⁻¹' energyBox a R)) :=
      ((Lp.memLp u).smul_measure hc).comp_measurePreserving hT
    have hKb : K ⊆ e ⁻¹' energyBox a R := fun y hy ↦
      (prod_mono subset_rfl ball_subset_closedBall) (hK hy).2
    exact (h₁.mono_measure (Measure.restrict_mono hKb le_rfl)).ofReal
  have hlim (φ : Coord → ℂ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
      (hs : tsupport φ ⊆ V₀) :
      Tendsto (fun j ↦ ∫ y, φ y * ((g j (e y) : ℝ) : ℂ)) l
        (𝓝 (∫ y, φ y * ((u (periodicEnergyCover (e y)) : ℝ) : ℂ))) := by
    refine (tendsto_integral_coordBox a U u hU hφ.continuous hc
      (fun y hy ↦ (hs hy).2)).congr fun j ↦ ?_
    apply integral_congr_ae
    have h := comp_conditionalBlowupSlowEquiv_of_ae_restrict (hval j) hV.measurableSet
    have h' := (ae_restrict_iff' (hV.measurableSet.preimage e.continuous.measurable)).1 h
    filter_upwards [h'] with y hy
    by_cases hyV : y ∈ e ⁻¹' V
    · have hy' : U j (periodicEnergyCover (e y)) = g j (e y) := hy hyV
      change φ y * ((U j (periodicEnergyCover (e y)) : ℝ) : ℂ) = _
      rw [hy']
    · rw [image_eq_zero_of_notMem_tsupport fun hn ↦ hyV (hV₀V (hs hn)), zero_mul, zero_mul]
  obtain ⟨V', v, hV', hxV', hV'V, hv, hw⟩ := exists_localWords_of_testLimit (l := l) D hV₀
    (fun j y ↦ ((g j (e y) : ℝ) : ℂ)) (fun y ↦ ((u (periodicEnergyCover (e y)) : ℝ) : ℂ))
    (fun K hK _ ↦ hmem K hK) hsm (fun K hK hKc ↦ hb K (hK.trans hV₀V) hKc) hlim hx₀
  exact ⟨V', v, hV', hxV', hV'V.trans hV₀V, hv, hw⟩

end NLW
