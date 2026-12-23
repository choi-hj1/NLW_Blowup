module

public import NLW.Acoustic.TimeLineTubeSetupActual

/-! # Source transport and readout on time-line charts

For Theorem 3(ii) the same Jacobian weight is used for the transverse lift and the directional jet.
Zero extension puts the chart source in a fixed weighted space, and componentwise restriction gives
a contractive jet readout.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "Tube" => ST × ℝ
local notation "Q" => TubeJetIndex (Fin 4)
local notation "I[" n "]" => Metric.ball (0 : ℝ) ((n : ℝ) + 1)
local notation "chart[" r "]" => Set.ofPred (fun η : ℝ ↦ |η| < r)

/-- The unrestricted Jacobian-weighted product measure. -/
noncomputable abbrev timeLineAmbientMeasure (v e : ℝ × ℝ) : Measure Tube :=
  (volume : Measure ST).prod (ENNReal.ofReal |planarDet v e| • (volume : Measure ℝ))

/-- The product measure on the longitudinal segment, spatial ball, and transverse chart. -/
noncomputable abbrev timeLineSourceChartMeasure (v e : ℝ × ℝ) (n : ℕ) (r R : ℝ) :
    Measure Tube :=
  (volume.restrict (I[n] ×ˢ Metric.ball (0 : Space) R)).prod
    (timeLineChartMeasure v e r)

private noncomputable abbrev timeLineSourceChartDomain (n : ℕ) (r R : ℝ) : Set Tube :=
  Set.prod (Set.prod (I[n]) (Metric.ball (0 : Space) R)) (chart[r])

/-- The transverse core used by the inserted tube operator. -/
abbrev timeLineSourceCore (r : ℝ) : Set Tube :=
  Set.ofPred (fun z : Tube ↦ |z.2| < r / 2)

private theorem measurableSet_transverse (r : ℝ) : MeasurableSet chart[r] :=
  (isOpen_lt continuous_abs continuous_const).measurableSet

private theorem measurableSet_chartDomain (n : ℕ) (r R : ℝ) :
    MeasurableSet (timeLineSourceChartDomain n r R) :=
  (Metric.isOpen_ball.measurableSet.prod Metric.isOpen_ball.measurableSet).prod
    (measurableSet_transverse r)

private theorem chartMeasure_eq_restrict (v e : ℝ × ℝ) (n : ℕ) (r R : ℝ) :
    timeLineSourceChartMeasure v e n r R =
      (timeLineAmbientMeasure v e).restrict (timeLineSourceChartDomain n r R) :=
  Measure.prod_restrict _ _

private theorem chartMeasure_le (v e : ℝ × ℝ) (n : ℕ) (r R : ℝ) :
    timeLineSourceChartMeasure v e n r R ≤ timeLineAmbientMeasure v e := by
  rw [chartMeasure_eq_restrict]
  exact Measure.restrict_le_self

private noncomputable def restrictTimeLineL2 {X : Type*} [MeasurableSpace X]
    {μ ν : Measure X} (h : ν ≤ μ) : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 ν :=
  Lp.LpToLpOfMeasureLeSMul (c := 1) ENNReal.one_ne_top (by simpa only [one_smul] using h)

private theorem coeFn_restrictTimeLineL2 {X : Type*} [MeasurableSpace X]
    {μ ν : Measure X} (h : ν ≤ μ) (u : Lp ℝ 2 μ) :
    (restrictTimeLineL2 h u : X → ℝ) =ᵐ[ν] u :=
  Lp.coeFn_LpToLpOfMeasureLeSMul _ _ u

private theorem norm_restrictTimeLineL2_apply_le {X : Type*} [MeasurableSpace X]
    {μ ν : Measure X} (h : ν ≤ μ) (u : Lp ℝ 2 μ) :
    ‖restrictTimeLineL2 h u‖ ≤ ‖u‖ := by
  rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (coeFn_restrictTimeLineL2 h u)]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top u) (eLpNorm_mono_measure u h)

/-- Extend a chart source by zero into the fixed weighted source space. -/
noncomputable def timeLineChartSource {v e : ℝ × ℝ} {n : ℕ} {r R : ℝ}
    (u : Lp ℝ 2 (timeLineSourceChartMeasure v e n r R)) :
    Lp ℝ 2 (timeLineAmbientMeasure v e) :=
  (show MemLp ((timeLineSourceChartDomain n r R).indicator u) 2
      (timeLineAmbientMeasure v e) from by
    rw [memLp_indicator_iff_restrict (measurableSet_chartDomain n r R).nullMeasurableSet,
      ← chartMeasure_eq_restrict]
    exact Lp.memLp u).toLp _

/-- Chart source extension preserves the weighted norm. -/
theorem norm_timeLineChartSource {v e : ℝ × ℝ} {n : ℕ} {r R : ℝ}
    (u : Lp ℝ 2 (timeLineSourceChartMeasure v e n r R)) :
    ‖timeLineChartSource u‖ = ‖u‖ := by
  rw [timeLineChartSource, Lp.norm_toLp,
    eLpNorm_indicator_eq_eLpNorm_restrict (measurableSet_chartDomain n r R).nullMeasurableSet,
    ← chartMeasure_eq_restrict, Lp.norm_def]

private noncomputable def coreOne (v e : ℝ × ℝ) (n : ℕ) (r R : ℝ) :
    Lp ℝ ∞ (timeLineSourceChartMeasure v e n r R) :=
  timeLineCoreCoefficientLp _ (timeLineSourceCore r) (fun _ ↦ 1)

private theorem coeFn_coreOne (v e : ℝ × ℝ) (n : ℕ) (r R : ℝ) :
    (coreOne v e n r R : Tube → ℝ) =ᵐ[timeLineSourceChartMeasure v e n r R]
      (timeLineSourceCore r).indicator (fun _ ↦ (1 : ℝ)) := by
  have hs : MeasurableSet (timeLineSourceCore r) :=
    (isOpen_lt (continuous_abs.comp continuous_snd) continuous_const).measurableSet
  exact coeFn_timeLineCoreCoefficientLp
    (MemLp.indicator hs.nullMeasurableSet (memLp_top_const (1 : ℝ)))

/-- Read an ambient source on the same core on which the inserted operator acts. -/
noncomputable def timeLineChartRhs (v e : ℝ × ℝ) (n : ℕ) (r R : ℝ) :
    Lp ℝ 2 (timeLineAmbientMeasure v e) →L[ℝ]
      Lp ℝ 2 (timeLineSourceChartMeasure v e n r R) :=
  ((ContinuousLinearMap.mul ℝ ℝ).holderL _ ∞ 2 2 (coreOne v e n r R)).comp
    (restrictTimeLineL2 (chartMeasure_le v e n r R))

/-- Restriction after extension recovers chart sources carried by the core. -/
theorem timeLineChartRhs_source {v e : ℝ × ℝ} {n : ℕ} {r R : ℝ}
    (u : Lp ℝ 2 (timeLineSourceChartMeasure v e n r R))
    (hu : ∀ᵐ z ∂timeLineSourceChartMeasure v e n r R,
      z ∉ timeLineSourceCore r → u z = 0) :
    timeLineChartRhs v e n r R (timeLineChartSource u) = u := by
  let w := restrictTimeLineL2 (chartMeasure_le v e n r R) (timeLineChartSource u)
  have hext : (timeLineChartSource u : Tube → ℝ) =ᵐ[timeLineAmbientMeasure v e]
      (timeLineSourceChartDomain n r R).indicator u := MemLp.coeFn_toLp _
  have hmem : ∀ᵐ z ∂timeLineSourceChartMeasure v e n r R,
      z ∈ timeLineSourceChartDomain n r R := by
    rw [chartMeasure_eq_restrict]
    exact ae_restrict_mem (measurableSet_chartDomain n r R)
  have hw : (w : Tube → ℝ) =ᵐ[timeLineSourceChartMeasure v e n r R] u := by
    refine (coeFn_restrictTimeLineL2 (chartMeasure_le v e n r R)
      (timeLineChartSource u)).trans ?_
    filter_upwards [hext.filter_mono (ae_mono (chartMeasure_le v e n r R)), hmem]
      with z hz hzs
    rw [hz, indicator_of_mem hzs]
  apply Lp.ext
  change ((ContinuousLinearMap.mul ℝ ℝ).holderL _ ∞ 2 2 (coreOne v e n r R) w :
    Tube → ℝ) =ᵐ[timeLineSourceChartMeasure v e n r R] u
  refine ((ContinuousLinearMap.mul ℝ ℝ).coeFn_holder (r := 2) (coreOne v e n r R) w).trans ?_
  filter_upwards [coeFn_coreOne v e n r R, hw, hu] with z hz hwz huz
  change coreOne v e n r R z * w z = u z
  rw [hz, hwz]
  by_cases h : z ∈ timeLineSourceCore r
  · rw [indicator_of_mem h, one_mul]
  · rw [indicator_of_notMem h, zero_mul, huz h]

/-- Lift the zeroth slot into the fixed source space with its chart norm intact. -/
theorem exists_timeLineChartSourceLift {v e : ℝ × ℝ} {n : ℕ} {r R : ℝ}
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (hs : tsupport χ ⊆ chart[r / 2])
    (F : AcousticSegmentJet 40 univ (Metric.ball (0 : Space) R)) :
    let μ₀ := volume.restrict (I[n] ×ˢ Metric.ball (0 : Space) R)
    let ν := timeLineChartMeasure v e r
    let Fs := acousticRestrictJet (I := I[n]) Metric.isOpen_ball.measurableSet F
    let u := timeLineLiftLp μ₀ ν χ (Fs (AcousticMultiIndex.zero 40))
    ∃ f : Lp ℝ 2 (timeLineAmbientMeasure v e),
      timeLineChartRhs v e n r R f = u ∧ ‖f‖ = ‖u‖ := by
  intro μ₀ ν Fs u
  let : SFinite (timeLineChartMeasure v e r) := sFinite_timeLineChartMeasure v e r
  have hχLp : MemLp χ 2 (timeLineChartMeasure v e r) :=
    memLp_timeLineChartCutoff hχ hc
  have hcoe : (u : Tube → ℝ) =ᵐ[timeLineSourceChartMeasure v e n r R]
      fun z ↦ χ z.2 * Fs (AcousticMultiIndex.zero 40) z.1 :=
    coeFn_timeLineLiftLp (μ := μ₀) (ν := timeLineChartMeasure v e r)
      (Lp.memLp (Fs (AcousticMultiIndex.zero 40))) hχLp
  refine ⟨timeLineChartSource u, timeLineChartRhs_source u ?_, norm_timeLineChartSource u⟩
  filter_upwards [hcoe] with z hz hzs
  have hzero : χ z.2 = 0 := image_eq_zero_of_notMem_tsupport (fun h ↦ hzs (hs h))
  rw [hz, hzero, zero_mul]

/-- The fixed square-sum energy space of ambient directional jets. -/
noncomputable abbrev TimeLineAmbientJet (v e : ℝ × ℝ) :=
  PiLp 2 (fun _ : AcousticMultiIndex 41 ↦ Lp ℝ 2 (timeLineAmbientMeasure v e))

private noncomputable def timeLineChartReadLinear (v e : ℝ × ℝ) (n : ℕ) (r R : ℝ) :
    TimeLineAmbientJet v e →ₗ[ℝ]
      AcousticWeakTubeJet 41 I[n] (Metric.ball (0 : Space) R) (timeLineChartMeasure v e r) where
  toFun U := WithLp.toLp 2 fun j ↦ restrictTimeLineL2 (chartMeasure_le v e n r R) (U j)
  map_add' U V := PiLp.ext fun j ↦ map_add (restrictTimeLineL2 _) (U j) (V j)
  map_smul' c U := PiLp.ext fun j ↦ map_smul (restrictTimeLineL2 _) c (U j)

private theorem norm_timeLineChartReadLinear_apply_le (v e : ℝ × ℝ) (n : ℕ) (r R : ℝ)
    (U : TimeLineAmbientJet v e) : ‖timeLineChartReadLinear v e n r R U‖ ≤ ‖U‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_le_sum fun j _ ↦ (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr ?_
  exact norm_restrictTimeLineL2_apply_le (chartMeasure_le v e n r R) (U j)

/-- Restrict all physical jet slots to a chart using only the directional jet. -/
noncomputable def timeLineChartRead (v e : ℝ × ℝ) (n : ℕ) (r R : ℝ) :
    TimeLineAmbientJet v e →L[ℝ]
      AcousticWeakTubeJet 41 I[n] (Metric.ball (0 : Space) R) (timeLineChartMeasure v e r) :=
  (timeLineChartReadLinear v e n r R).mkContinuous 1 fun U ↦ by
    rw [one_mul]
    exact norm_timeLineChartReadLinear_apply_le v e n r R U

/-- The chart readout bound is independent of the chart length and width. -/
theorem norm_timeLineChartRead_le_one (v e : ℝ × ℝ) (n : ℕ) (r R : ℝ) :
    ‖timeLineChartRead v e n r R‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro U
  rw [one_mul]
  exact norm_timeLineChartReadLinear_apply_le v e n r R U

/-- Theorem 3(ii). The source and readout use the fixed ambient spaces. Extension of the lifted
zeroth slot and contraction of the directional jet give the source and uniform budget clauses of the
tube (5.40) reduction. -/
theorem graphCarrierTimeLineRightInverse_of_chart_source_lift
    {ι H : Type*} [NormedAddCommGroup H]
    {v e : ℝ × ℝ} (hv : v.1 ≠ 0) (hirr : Irrational (v.2 / v.1)) (he : planarDet v e ≠ 0)
    {α R : ℝ} {profile : ℝ → ST → ℝ}
    {δmax γmax ε εB k Cb s ρ σ : ℝ}
    (hδ : 0 < δmax) (hγ : 0 < γmax) (hε : 0 < ε)
    (hεB : 0 < εB) (hk : 0 ≤ k) (hsB : 0 ≤ s) (hρ : 0 < ρ) (hσ : 0 < σ)
    (hks : 0 < k + s)
    (hSetup : let B := Metric.ball (0 : Space) R
      let Ω := (univ : Set ℝ) ×ˢ B
      ∀ δ ∈ Icc 0 δmax, ∀ γ : ℝ, |γ| ≤ γmax → ∀ ψ : ST → ℝ,
      ContDiffOn ℝ (48 : ℕ) ψ Ω →
      (∀ j ≤ (48 : ℕ), ∀ z ∈ Ω, ‖iteratedFDerivWithin ℝ j (ψ - profile δ) Ω z‖ ≤ ε) →
      let a := graphTrialTimeLineCoefficient α δ γ ψ
      ∃ a₀ : Q → Tube → ℝ, (∀ q, Measurable (a₀ q)) ∧
        (∀ n : ℕ, ∀ q, ContinuousOn (a₀ q)
          ((Metric.closedBall (0 : ℝ) ((n : ℝ) + 1) ×ˢ Metric.closedBall 0 R) ×ˢ univ)) ∧
        (∀ q, Continuous (fun z ↦ a q z - a₀ q (z, 0))) ∧
        (∀ q, MemLp (a q) ∞ (volume.restrict Ω)) ∧
        ∀ F : AcousticSegmentJet 40 univ B,
          (∀ (p q : AcousticMultiIndex 40) i, p.IsSuccessor q i →
            AcousticSegmentIBP Ω i (F p) (F q)) →
          ∀ (n : ℕ) (r : ℝ) (χ : ℝ → ℝ), 0 < r →
          InjOn (torusTube v e) {z | |z.1| < 2 * ((n : ℝ) + 1) ∧ |z.2| < r} →
          ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ chart[r / 2] →
          eLpNorm χ 2 (ENNReal.ofReal |planarDet v e| • volume) = 1 →
          let ν := timeLineChartMeasure v e r
          let μ := timeLineSourceChartMeasure v e n r R
          let a₁ := acousticTubeCoefficientWithInsertion v e ((n : ℝ) + 1) r a₀
            (fun q z ↦ a q z - a₀ q (z, 0))
          let b : Q → Lp ℝ ∞ μ := fun q ↦ timeLineCoreCoefficientLp μ (timeLineSourceCore r) (a₁ q)
          let read := timeLineChartRead v e n r R
          let rhs := timeLineChartRhs v e n r R
          ∃ (G : Lp ℝ 2 (timeLineAmbientMeasure v e) →L[ℝ] TimeLineAmbientJet v e)
            (P : ι → TimeLineAmbientJet v e →L[ℝ] Lp ℝ 2 (timeLineAmbientMeasure v e))
            (D : Set (Lp ℝ 2 (timeLineAmbientMeasure v e)))
            (test : ι → Lp ℝ 2 μ → AcousticWeakTubeJet 41 I[n] B ν →L[ℝ] ℝ)
            (l : Filter ι),
            l.NeBot ∧ Dense D ∧
            (∀ i, IsCompactOperator (P i)) ∧ TubeBasicB H G P D εB k Cb s ρ σ ∧
            (∀ g, IsAcousticDirichletTubeJet chart[r] (read (G g))) ∧
            (∀ y, Tendsto (fun i ↦ test i y) l
              (𝓝 ((innerSL ℝ y).comp (acousticWeakTubeOperator (by decide : 2 ≤ 41) b)))) ∧
            (∀ i y g, test i y (read (G g)) = ⟪y, rhs (g + P i (G g))⟫_ℝ)) :
    GraphCarrierTimeLineRightInverse α R profile := by
  have hK : 0 ≤ ρ * (32 * (k + s) / εB) * σ :=
    (tubeBasicBConst_pos hεB hρ hσ hks).le
  refine graphCarrierTimeLineRightInverse_of_tubeBasicB_lift_budget
    (ι := ι) (E := TimeLineAmbientJet v e) (S := Lp ℝ 2 (timeLineAmbientMeasure v e))
    (H := H) (Cb := Cb) (M := 1)
    hv hirr he hδ hγ hε hK zero_le_one hεB hk hsB hρ hσ hks ?_
  intro B Ω δ hδ' γ hγ' ψ hψ hclose
  obtain ⟨a₀, ha₀, hcont, hdiff, hbound, hchart⟩ := hSetup δ hδ' γ hγ' ψ hψ hclose
  refine ⟨a₀, ha₀, hcont, hdiff, hbound, ?_⟩
  intro F hF n r χ hr hi hχ hc hs hn
  obtain ⟨G, P, D, test, l, hl, hD, hP, hB, hd, ht, hp⟩ :=
    hchart F hF n r χ hr hi hχ hc hs hn
  obtain ⟨f, hf, hfnorm⟩ :=
    exists_timeLineChartSourceLift (v := v) (e := e) (n := n) (r := r) hχ hc hs F
  let Fs := acousticRestrictJet (I := I[n]) Metric.isOpen_ball.measurableSet F
  let u := Fs (AcousticMultiIndex.zero 40)
  have hu := Lp.memLp u
  refine ⟨G, P, D, timeLineChartRead v e n r R, test, timeLineChartRhs v e n r R,
    f, l, hl, hD, hP, hB, hd, ht, hp, hu, hf, ?_, ?_, ?_⟩
  · change ‖f‖ ≤ 1 * ‖timeLineChartRhs v e n r R f‖
    rw [hf, one_mul]
    exact hfnorm.le
  · change ‖hu.toLp u‖ ≤ ‖Fs‖
    rw [Lp.toLp_coeFn]
    exact PiLp.norm_apply_le Fs (AcousticMultiIndex.zero 40)
  · simpa only [mul_one, one_mul] using
      mul_le_mul_of_nonneg_right (norm_timeLineChartRead_le_one v e n r R) hK

end NLW
