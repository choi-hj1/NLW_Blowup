module

public import NLW.Acoustic.PlateauPhysicalLogBalances
public import NLW.Acoustic.GraphJoinCurrentReadout
import all NLW.Scalar.WeylPolynomialTests

/-! # Compact support and comparison readouts on the logarithmic faces

The signed extractions retain unit direction after rescaling. On the band
face this gives a compact carrier for the polarized comparison limit. On
a finite interval the physical cutoff also bounds the magnitude.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace Matrix NNReal ENNReal Topology

namespace NLW

local notation "Ray" => (Fin 11 → ℝ)
local notation "Carrier" o:max => Subtype (fun x : WeylTestAmbient ↦
  x ∈ weylPolynomialTestSet (o + 1) (closedBall (0 : Space) 1))
local notation "BandPoint" => WeylPhaseAmbient × Space × Space
local notation "Mat₂" => Matrix (Fin 2) (Fin 2) ℂ

/-- The unit-direction ray states over the carrier, with magnitude in `J`. -/
@[expose] def graphJoinLogFaceStates (outer : ℝ) (J : Set ℝ) : Set Ray :=
  logFaceResolvedToRay ''
    (torusPhaseSet ×ˢ (closedBall (0 : Space) (outer + 1) ×ˢ
      (J ×ˢ sphere (0 : Space) 1)))

theorem isCompact_graphJoinLogFaceStates (outer : ℝ) {J : Set ℝ} (hJ : IsCompact J) :
    IsCompact (graphJoinLogFaceStates outer J) :=
  (isCompact_torusPhaseSet.prod
    ((isCompact_closedBall _ _).prod (hJ.prod (isCompact_sphere _ _)))).image
      logFaceResolvedToRay.continuous

theorem graphJoinLogFaceStates_magnitude {outer : ℝ} {J : Set ℝ} {r : Ray}
    (hr : r ∈ graphJoinLogFaceStates outer J) : r 10 ∈ J := by
  obtain ⟨q, hq, rfl⟩ := hr
  change q.2.2.1 ∈ J
  exact hq.2.2.1

private theorem graphJoinRayCoordinates_mem_logFaceStates {outer : ℝ} {J : Set ℝ}
    (κ : WeylTestAmbient → ℝ) (x : Carrier outer)
    (hd : ‖x.val.2.2.1‖ = 1) (hk : κ x.val ∈ J) :
    graphJoinRayCoordinates κ x.val ∈ graphJoinLogFaceStates outer J := by
  let r := graphJoinRayCoordinates κ x.val
  have hx : x.val ∈ weylPhaseTorus ×ˢ (closedBall (0 : Space) (outer + 1) ×ˢ
      (closedBall (0 : Space) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))) :=
    x.property
  refine ⟨logFaceRayToResolved r, ?_, logFaceResolvedToRay_rayToResolved r⟩
  change logFaceRayToResolved (graphJoinRayCoordinates κ x.val) ∈ _
  rw [logFaceRayToResolved_graphJoinRayCoordinates, hd, inv_one, one_smul]
  exact ⟨graph_join_carrier_chart_phase_mem x, hx.2.1, hk, mem_sphere_zero_iff_norm.mpr hd⟩

private theorem ae_mem_graphJoinLogFaceStates {outer : ℝ} {J : Set ℝ}
    (hJ : IsCompact J) {μ : Measure (Carrier outer)}
    (hd : ∀ᵐ x ∂μ, ‖x.val.2.2.1‖ = 1)
    {D : Set (Carrier outer)} (hD : MeasurableSet D)
    {κ : WeylTestAmbient → ℝ} (hκ : Measurable κ)
    {w : Carrier outer → ℝ≥0} (hw : Measurable w)
    (hmag : ∀ x ∈ D, w x ≠ 0 → κ x.val ∈ J) :
    ∀ᵐ r ∂logFaceRescaledMeasure μ D (fun x ↦ graphJoinRayCoordinates κ x.val) w,
      r ∈ graphJoinLogFaceStates outer J := by
  unfold logFaceRescaledMeasure
  have he : Measurable (fun x : Carrier outer ↦ graphJoinRayCoordinates κ x.val) :=
    (measurable_graphJoinRayCoordinates hκ).comp measurable_subtypeVal
  refine (ae_map_iff he.aemeasurable
    (isCompact_graphJoinLogFaceStates outer hJ).measurableSet).mpr ?_
  rw [ae_withDensity_iff hw.coe_nnreal_ennreal, ae_restrict_iff' hD]
  exact hd.mono fun x hx hface hweight ↦
    graphJoinRayCoordinates_mem_logFaceStates κ x hx
      (hmag x hface (ENNReal.coe_ne_zero.mp hweight))

/-- In step 2 of the proof of Proposition 8.1, the weighted band measure retains the unit-direction
states of the extraction and has magnitude exactly one. -/
theorem ae_mem_graphJoinLogFaceBandStates {outer : ℝ} {μ : Measure (Carrier outer)}
    (hd : ∀ᵐ x ∂μ, ‖x.val.2.2.1‖ = 1) {φ : ℝ → ℝ≥0} (hφ : Measurable φ) :
    ∀ᵐ r ∂logFaceRescaledMeasure μ (graphJoinInfiniteFrequencyFace outer)
      (fun x ↦ graphJoinRayCoordinates (fun _ ↦ 1) x.val) (fun x ↦ φ x.val.2.2.2.2),
      r ∈ graphJoinLogFaceStates outer ({1} : Set ℝ) ∧ r 10 = 1 := by
  have hs := ae_mem_graphJoinLogFaceStates (J := ({1} : Set ℝ)) isCompact_singleton hd
    measurableSet_graphJoinInfiniteFrequencyFace (κ := fun _ ↦ 1) measurable_const
    (hφ.comp measurable_carrier_l) (fun _ _ _ ↦ mem_singleton_iff.mpr rfl)
  exact hs.mono fun _ hx ↦ ⟨hx, mem_singleton_iff.mp (graphJoinLogFaceStates_magnitude hx)⟩

/-- In step 1 of the proof of Proposition 8.1, the physical cutoff bounds the resolved magnitude on
both sides and preserves the unit-direction carrier. -/
theorem ae_mem_graphJoinPhysicalLogCutoffStates {outer : ℝ} {μ : Measure (Carrier outer)}
    (hdirection : ∀ᵐ x ∂μ, ‖x.val.2.2.1‖ = 1)
    {a lo hi d : ℝ} (hal : a < lo) (hhd : hi < d) :
    let ψ (t : ℝ) := Real.toNNReal (physicalLogCutoff a lo hi d (t / (1 - t)))
    ∀ᵐ r ∂logFaceRescaledMeasure μ (graphJoinFiniteLogFace outer)
      (fun x ↦ graphJoinRayCoordinates graphJoinCompactMagnitude x.val)
      (fun x ↦ ψ x.val.2.2.2.1),
      r ∈ graphJoinLogFaceStates outer (Icc a d) := by
  intro ψ
  have hsmooth : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have hχ : Continuous (physicalLogCutoff a lo hi d) := by
    unfold physicalLogCutoff
    exact (hsmooth.continuous.comp
      ((continuous_id.sub continuous_const).div_const _)).mul
      (hsmooth.continuous.comp ((continuous_const.sub continuous_id).div_const _))
  have hψ : Measurable ψ :=
    continuous_real_toNNReal.measurable.comp
      (hχ.measurable.comp (measurable_id.div (measurable_const.sub measurable_id)))
  refine ae_mem_graphJoinLogFaceStates isCompact_Icc hdirection
    measurableSet_graphJoinFiniteLogFace measurable_graphJoinCompactMagnitude
    (hψ.comp measurable_carrier_u) ?_
  intro x _ hx
  let t := graphJoinCompactMagnitude x.val
  have hn : Real.toNNReal (physicalLogCutoff a lo hi d t) ≠ 0 := hx
  change t ∈ Icc a d
  constructor
  · refine le_of_not_gt fun ht ↦ hn ?_
    have hz : physicalLogCutoff a lo hi d t = 0 := by
      unfold physicalLogCutoff
      rw [Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht.le) (sub_nonneg.mpr hal.le)),
        zero_mul]
    simp [hz]
  · refine le_of_not_gt fun ht ↦ hn ?_
    have hz : physicalLogCutoff a lo hi d t = 0 := by
      unfold physicalLogCutoff
      rw [Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht.le) (sub_nonneg.mpr hhd.le)),
        mul_zero]
    simp [hz]

/-- The logarithmic band cutoff in the compactified carrier coordinate. -/
@[expose] def graphJoinActualLogBandCutoff (t : ℝ) : ℝ≥0 :=
  Real.toNNReal (compactifyProfile graphJoinBandTopCutoff 0 t)

private theorem graphJoinActualLogBandCutoff_coe (t : ℝ) :
    (graphJoinActualLogBandCutoff t : ℝ) = compactifyProfile graphJoinBandTopCutoff 0 t := by
  apply Real.coe_toNNReal
  unfold compactifyProfile
  split
  · exact (graph_join_log_band_cutoff_spec.2.2.1 _).1
  · exact le_rfl

theorem measurable_graphJoinActualLogBandCutoff : Measurable graphJoinActualLogBandCutoff := by
  apply continuous_real_toNNReal.measurable.comp
  unfold compactifyProfile
  exact (graph_join_log_band_cutoff_spec.1.continuous.measurable.comp
    (measurable_id.div (measurable_const.sub measurable_id))).ite
    (measurableSet_lt measurable_id measurable_const) measurable_const

theorem graphJoinActualLogBandCutoff_le_one (t : ℝ) : graphJoinActualLogBandCutoff t ≤ 1 := by
  apply NNReal.coe_le_coe.mp
  rw [graphJoinActualLogBandCutoff_coe]
  change compactifyProfile graphJoinBandTopCutoff 0 t ≤ (1 : ℝ)
  unfold compactifyProfile
  split
  · exact (graph_join_log_band_cutoff_spec.2.2.1 _).2
  · exact zero_le_one

namespace GraphJoinFailureSequence

private theorem plateau_bandComparison_chart
    (Blim : WeylPhaseAmbient × Space → Space →L[ℝ] Space) {c' : ℝ} (hc' : 0 < c')
    (x : WeylTestAmbient) (hd : ‖x.2.2.1‖ = 1) :
    bandReadoutChart (graphJoinBandComparisonPoint Blim c' x) =
      graphJoinRayCoordinates (fun _ ↦ 1) x := by
  let q := ⟪x.2.2.1, Blim (x.1, x.2.1) x.2.2.1⟫_ℝ
  let s := (Real.sqrt (positiveMetricFloor c' q))⁻¹
  have hpos : 0 < positiveMetricFloor c' q := by
    unfold positiveMetricFloor
    by_cases hq : q ≤ c' / 2
    · rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr hq) (by positivity)), zero_mul, add_zero]
      positivity
    · exact add_pos_of_pos_of_nonneg (by positivity)
        (mul_nonneg (Real.smoothTransition.nonneg _) (sub_nonneg.mpr (le_of_not_ge hq)))
  have hs : 0 < s := inv_pos.mpr (Real.sqrt_pos.2 hpos)
  have hdir : ‖s • x.2.2.1‖⁻¹ • (s • x.2.2.1) = x.2.2.1 := by
    rw [norm_smul, Real.norm_of_nonneg hs.le, hd, mul_one, smul_smul,
      inv_mul_cancel₀ hs.ne', one_smul]
  apply (Function.LeftInverse.injective logFaceResolvedToRay_rayToResolved)
  change logFaceRayToResolved (graphJoinRayCoordinates (fun _ ↦ 1)
      (x.1, x.2.1, s • x.2.2.1, (1, 0))) =
    logFaceRayToResolved (graphJoinRayCoordinates (fun _ ↦ 1) x)
  rw [logFaceRayToResolved_graphJoinRayCoordinates, logFaceRayToResolved_graphJoinRayCoordinates]
  simp only [hdir, hd, inv_one, one_smul]

variable {δ h₀ c₀ c₁ a outer : ℝ} {ho : 0 < outer} {rate : ℝ × ℝ} {L₁ L₂ : ℝ}
  {Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space}
  {F : ℝ → AdjointProfiles 3 (2 * Real.pi)}
  {g : ℝ → ℝ → ℝ → Fin 3 → Fin 3 → Space → ℝ}
  (S : GraphJoinFailureSequence δ h₀ c₀ c₁ a outer ho rate L₁ L₂ Bcomp F g)

/-- In Section 8.9, construct bounded comparison tests for the outer limit of the actual extracted
measures. One measurable control reads the polarized limit for every smooth ray test. -/
theorem exists_actual_logBandComparisonLimit
    (hB : Measurable Bcomp) {c' : ℝ} (hc' : 0 < c')
    {n w : ℕ → ℝ} (hn : Tendsto n atTop atTop) (hw : ∀ J, 0 < w J)
    (hw₁ : ∀ᶠ J in atTop, w J ≤ 1)
    (A : Ray → ℝ →ᵃ[ℝ] (Ray × ℝ))
    (hA : Continuous (fun z : Ray × ℝ ↦ A z.1 z.2)) :
    let φ := graphJoinActualLogBandCutoff
    ∃ u : Ray → ℝ, Measurable u ∧ (∀ x, |u x| ≤ 1) ∧
      (∀ᵐ x ∂S.logFaceBandMeasure φ,
        x ∈ graphJoinLogFaceStates outer ({1} : Set ℝ) ∧ x 10 = 1 ∧ |u x| ≤ 1) ∧
      ∀ f : Ray → ℝ, ContDiff ℝ ∞ f →
        ∃ Q : BandPoint → Mat₂,
          Tendsto (logBandComparisonLimit S.μ Bcomp c' graphJoinBandStep
            graphJoinBandTopCutoff n w Q Subtype.val) atTop
            (𝓝 (∫ x, fderiv ℝ f x (A x (u x)).1 +
              (A x (u x)).2 * f x ∂S.logFaceBandMeasure φ)) := by
  classical
  intro φ
  let K := graphJoinLogFaceStates outer ({1} : Set ℝ)
  have hK : IsCompact K := isCompact_graphJoinLogFaceStates outer isCompact_singleton
  have hμ := ae_mem_graphJoinLogFaceBandStates S.ae_unit_direction_sign
    measurable_graphJoinActualLogBandCutoff
  have hfin : IsFiniteMeasure (S.logFaceBandMeasure φ) :=
    S.isFiniteMeasure_logFaceBandMeasure graphJoinActualLogBandCutoff_le_one
  obtain ⟨_, hstep, hleft, _, _⟩ := graph_join_band_step_spec
  obtain ⟨u, hu, hub, hread⟩ := S.exists_tendsto_logBandComparisonLimit_current_readout
    hB hc' measurable_graphJoinActualLogBandCutoff graphJoinActualLogBandCutoff_le_one
    graphJoinActualLogBandCutoff_coe hn hw hw₁ graph_join_band_step_spec.1.continuous.measurable
    (fun x ↦ (hstep x).1) (fun x ↦ (hstep x).2) hleft hA
  refine ⟨u, hu, hub, hμ.mono fun x hx ↦ ⟨hx.1, hx.2, hub x⟩, ?_⟩
  intro f hf
  let L (v : ℝ) (x : Ray) := fderiv ℝ f x (A x v).1 + (A x v).2 * f x
  let M (x : Ray) := graphJoinCurrentReadoutMatrix (L 0 x) (L 1 x - L 0 x)
  let Q (y : BandPoint) := if bandReadoutChart y ∈ K then M (bandReadoutChart y) else 0
  have hr : Measurable bandReadoutChart :=
    (measurable_graphJoinRayCoordinates measurable_const).comp
      (measurable_fst.prodMk (measurable_snd.fst.prodMk
        (measurable_snd.snd.prodMk measurable_const)))
  have hL (v : ℝ) : Continuous (L v) := by
    have hv : Continuous (fun x : Ray ↦ A x v) :=
      hA.comp (continuous_id.prodMk continuous_const)
    exact ((hf.continuous_fderiv (by simp)).clm_apply hv.fst).add
      (hv.snd.mul hf.continuous)
  have hM : Continuous M := by
    unfold M graphJoinCurrentReadoutMatrix
    exact ((Complex.continuous_ofReal.comp ((hL 0).div_const 2)).smul continuous_const).add
      ((Complex.continuous_ofReal.comp ((hL 1).sub (hL 0))).smul continuous_const)
  let T (j : Fin 4) (x : Ray) :=
    Matrix.trace (M x * weylPolarizationMatrix (Pi.single j 1))
  have hT (j : Fin 4) : Continuous (T j) := by
    have hmul : Continuous (fun x ↦ M x * weylPolarizationMatrix (Pi.single j 1)) :=
      hM.matrix_mul continuous_const
    unfold T Matrix.trace
    exact continuous_finsetSum _ fun i _ ↦ hmul.matrix_elem i i
  have htrace (j : Fin 4) (y : BandPoint) :
      Matrix.trace (Q y * weylPolarizationMatrix (Pi.single j 1)) =
        if bandReadoutChart y ∈ K then T j (bandReadoutChart y) else 0 := by
    by_cases hy : bandReadoutChart y ∈ K <;> simp [Q, T, hy]
  have hQ (j : Fin 4) :
      Measurable (fun y ↦ Matrix.trace (Q y * weylPolarizationMatrix (Pi.single j 1))) := by
    simp_rw [htrace]
    exact ((hT j).measurable.comp hr).ite
      (hr hK.isClosed.measurableSet) measurable_const
  have hb (j : Fin 4) :
      ∃ C : ℝ, ∀ y, ‖Matrix.trace (Q y * weylPolarizationMatrix (Pi.single j 1))‖ ≤ C := by
    obtain ⟨C, hC⟩ := (hK.image (hT j)).isBounded.exists_norm_le
    refine ⟨max C 0, fun y ↦ ?_⟩
    rw [htrace]
    split
    · rename_i hy
      exact (hC _ ⟨bandReadoutChart y, hy, rfl⟩).trans (le_max_left _ _)
    · simpa only [norm_zero] using (le_max_right C 0)
  have hdir (j : Fin 4) : ∀ᵐ x ∂S.μ j, ‖x.val.2.2.1‖ = 1 := by
    have hj := S.isFiniteMeasure j
    have hρ : (1 - graphSourceCutoff zero_lt_one one_lt_two (0 : Space) : ℝ) = 0 := by
      obtain ⟨_, _, _, _, hz⟩ :=
        graph_source_cutoff_spec (zero_lt_one : (0 : ℝ) < 1) one_lt_two
      rw [hz 0 (by simp), sub_self]
    exact ae_norm_direction_eq_one_of_evaluatedWeyl_limit (S.μ j) hρ (S.tendsto_pairing j)
  have hmatch (j : Fin 4) : ∀ᵐ x ∂S.μ j, x ∈ graphJoinInfiniteFrequencyFace outer →
      Q (graphJoinBandComparisonPoint Bcomp c' x.val) =
        M (bandReadoutChart (graphJoinBandComparisonPoint Bcomp c' x.val)) := by
    filter_upwards [hdir j] with x hx
    intro _
    have hk : bandReadoutChart (graphJoinBandComparisonPoint Bcomp c' x.val) ∈ K := by
      rw [plateau_bandComparison_chart Bcomp hc' x.val hx]
      exact graphJoinRayCoordinates_mem_logFaceStates (fun _ ↦ 1) x hx
        (mem_singleton_iff.mpr rfl)
    exact ite_eq_left hk
  have hi := integrable_bandTransport_coefficients hK
    (show ∀ᵐ x ∂S.logFaceBandMeasure φ, x ∈ K from hμ.mono fun _ hx ↦ hx.1) hA hf
  exact ⟨Q, hread f hf Q hi.1 hi.2 hQ hb hmatch⟩

end GraphJoinFailureSequence

end NLW
