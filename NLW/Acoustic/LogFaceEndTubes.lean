module

public import NLW.Acoustic.GraphJoinVanishingAssembly
import all NLW.Scalar.WeylPolynomialTests
import Mathlib.Topology.TietzeExtension

/-! # Exclusion at the ends of the logarithmic face

At zero magnitude the direction remains part of the state. The two low-frequency
transport laws give separate stationary measures with fixed controls. A singleton
control graph on each copy produces a resolved class (ii) path, so the weighted
ray geometry excludes both copies. The band cutoff covers the common corner.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ContDiff NNReal Topology

namespace NLW

local notation "Carrier" r => weylPolynomialTestSet (r + 1) (closedBall (0 : Space) 1)
local notation "Ray" => ResolvedRayPhase Space

/-- The logarithmic face at zero compactified magnitude. -/
@[expose] def graphJoinZeroMagnitudeFace (outer : ℝ) : Set ↥(Carrier outer) :=
  {x | x.val.2.2.2.2 = 0 ∧ x.val.2.2.2.1 = 0}

/-- The resolved states of the zero-magnitude face with unit direction. -/
@[expose] def graphJoinZeroMagnitudeStates (outer : ℝ) : Set Ray :=
  torusPhaseSet ×ˢ
    (closedBall (0 : Space) (outer + 1) ×ˢ
      (({0} : Set ℝ) ×ˢ sphere (0 : Space) 1))

private theorem exists_end_face_field_extension {K : Set Ray} {F : Ray → Ray × ℝ}
    (hK : IsCompact K) (hF : ContinuousOn F K) :
    ∃ G : Ray → Ray × ℝ, Continuous G ∧ EqOn G F K := by
  let L := (Module.finBasis ℝ (Ray × ℝ)).equivFunL
  let fK : C(K, Fin (Module.finrank ℝ (Ray × ℝ)) → ℝ) :=
    ⟨fun q ↦ L (F q), L.continuous.comp hF.domRestrict⟩
  obtain ⟨g, hg⟩ := fK.exists_restrict_eq hK.isClosed
  refine ⟨fun q ↦ L.symm (g q), L.symm.continuous.comp g.continuous, ?_⟩
  intro q hq
  have h := congrArg (fun H : C(K, Fin (Module.finrank ℝ (Ray × ℝ)) → ℝ) ↦ H ⟨q, hq⟩) hg
  change g q = L (F q) at h
  change L.symm (g q) = F q
  rw [h, L.symm_apply_apply]

/-- Step 1 of the proof of Proposition 8.1 at `k = 0`, with Lemma 8.11. The separate stationary law
at zero magnitude and the resolved class (ii) geometry exclude a fixed-control copy.
-/
theorem measure_eq_zero_of_resolved_zero_magnitude_stationarity
    {μ : Measure Ray} [IsFiniteMeasure μ] {K : Set Ray}
    {k m : TorusRayPhase Space → ℝ} {Ω : ℝ × ℝ} {δ c w σ : ℝ}
    (hK : IsCompact K) (hphase : K ⊆ resolvedRayPhaseSet)
    (hradius : ∀ q ∈ K, q.2.2.1 = 0) (hμ : ∀ᵐ q ∂μ, q ∈ K)
    (hk : ∀ q ∈ K, ContDiffAt ℝ 2 k (resolvedRayUnit q))
    (hm : ∀ q ∈ K, ContDiffAt ℝ 2 m (resolvedRayUnit q))
    (hkh : torus_ray_pos_homogeneous k) (hp : ∀ q ∈ K, 0 < k (resolvedRayUnit q))
    (hδ : δ < 1) (hw : 1 ≤ w) (hc : 3 / 4 ≤ c) (hσ : σ = w ∨ σ = -w)
    {orientation : ResolvedRayOrientation K (resolvedRayVelocity k m Ω δ) w}
    (geometry : ResolvedRayWeightedGeometry orientation w)
    (hweak : ∀ f : Ray → ℝ, ContDiff ℝ ∞ f →
      (∫ q, fderiv ℝ f q (resolvedRayVelocity k m Ω δ q σ) +
        ((2 * c + resolvedRayError k m Ω q) * σ) * f q ∂μ) = 0) :
    μ = 0 := by
  let F : Ray → Ray × ℝ := fun q ↦
    (resolvedRayVelocity k m Ω δ q σ, (2 * c + resolvedRayError k m Ω q) * σ)
  have hF : ContinuousOn F K := by
    intro q hq
    have hvel := (contDiffAt_resolved_rayVelocity (n := 1) Ω δ (p := (q, σ))
      (hk q hq) (hm q hq)).comp q
        (contDiffAt_id.prodMk (contDiffAt_const (c := σ)))
    have herr := contDiffAt_resolved_rayError (n := 1) Ω (hk q hq) (hm q hq) (hp q hq)
    exact (hvel.continuousAt.prodMk
      ((continuousAt_const.add herr.continuousAt).mul continuousAt_const)).continuousWithinAt
  obtain ⟨G, hG, hGF⟩ := exists_end_face_field_extension hK hF
  let A (q : Ray) : ℝ →ᵃ[ℝ] (Ray × ℝ) := AffineMap.const ℝ ℝ (G q)
  let C : Set (Ray × ℝ) := K ×ˢ {σ}
  have hA : Continuous (fun z : Ray × ℝ ↦ A z.1 z.2) := by
    simpa only [A, AffineMap.const_apply, Function.comp_def] using
      hG.comp (continuous_fst : Continuous (Prod.fst : Ray × ℝ → Ray))
  have hfixed {q : Ray} {v : ℝ} (hv : v ∈ controlInterval C q) : v = σ := by
    obtain ⟨lo, hi, hlo, hhi, hl, hh⟩ := hv
    have hlo' : lo = σ := mem_singleton_iff.mp hlo.2
    have hhi' : hi = σ := mem_singleton_iff.mp hhi.2
    exact le_antisymm (hhi' ▸ hh) (hlo' ▸ hl)
  have hfield (q : Ray) (hq : q ∈ K) (v : ℝ) : A q v = F q := by
    simpa only [A, AffineMap.const_apply] using hGF hq
  have hstat (f : Ray → ℝ) (hf : ContDiff ℝ ∞ f) :
      (∫ q, fderiv ℝ f q (A q σ).1 + (A q σ).2 * f q ∂μ) = 0 := by
    calc
      _ = ∫ q, fderiv ℝ f q (resolvedRayVelocity k m Ω δ q σ) +
              ((2 * c + resolvedRayError k m Ω q) * σ) * f q ∂μ :=
        integral_congr_ae (hμ.mono fun q hq ↦ by rw [hfield q hq σ])
      _ = 0 := hweak f hf
  have hcontrol : ∀ᵐ q ∂μ, q ∈ K ∧ σ ∈ controlInterval C q :=
    hμ.mono fun q hq ↦ ⟨hq, ⟨σ, σ, ⟨hq, rfl⟩, ⟨hq, rfl⟩, le_rfl, le_rfl⟩⟩
  have hzero : ∀ᵐ q ∂(0 : Measure Ray), q ∈ K ∧ σ ∈ controlInterval C q := by
    simp
  refine (measures_eq_zero_of_summed_ambient_weak_stationarity
    (μ₁ := μ) (μ₂ := 0) (u₁ := fun _ ↦ σ) (u₂ := fun _ ↦ σ) (B := fun _ ↦ σ)
    hK (hK.prod isCompact_singleton) hA continuous_const.continuousOn
    (fun _ _ hv ↦ (hfixed hv).symm) measurable_const.aemeasurable
    measurable_const.aemeasurable hcontrol hzero (fun f hf ↦ by
      simpa only [integral_zero_measure, add_zero] using hstat f hf) ?_).1
  intro L x I v hlip hx hv _ _ hd _
  have hxK (t : ℝ) : x t ∈ K := hx (mem_univ t)
  have hvσ : ∀ᵐ t ∂volume, v t = σ := hd.mono fun _ ht ↦ hfixed ht.1
  have hrad (t : ℝ) : resolvedRayAmbientMagnitude k (x t) = 0 := by
    rw [resolved_rayAmbientMagnitude_eq (hphase (hxK t)), resolvedRayMagnitude,
      hradius _ (hxK t), zero_mul]
  have hw₀ : 0 ≤ w := zero_le_one.trans hw
  have hσabs : |σ| = w := by
    rcases hσ with rfl | rfl
    · exact abs_of_nonneg hw₀
    · rw [abs_neg, abs_of_nonneg hw₀]
  have hpath : is_classTwoPath K (resolvedRayAmbientMagnitude k) 0 w w 0
      (resolvedRayActionField k m Ω δ c) x v := by
    refine ⟨hx, fun t ↦ by rw [hrad t]; exact ⟨le_rfl, le_rfl⟩, hv,
      fun _ _ ↦ (LipschitzWith.prod_fst.comp hlip).lipschitzOnWith.absolutelyContinuousOnInterval,
      hvσ.mono (fun _ ht ↦ by rw [ht, hσabs]), ?_, ?_⟩
    · filter_upwards [hd, hvσ] with t ht hvt
      apply ht.2.1.congr_deriv
      rw [hfield _ (hxK t), hvt, resolvedRayActionField_apply]
    · refine ⟨fun _ ↦ 0, fun _ _ _ ↦ le_rfl, fun _ ↦ le_rfl, rfl, ?_, ?_⟩
      · intro ε hε
        exact ⟨1, zero_lt_one, fun _ _ ↦ hε.le⟩
      · intro J _ _
        refine ⟨σ, hσ, (ae_restrict_of_ae hvσ).mono fun t ht ↦ ?_⟩
        simp only [ht, sub_self, abs_zero, le_rfl, implies_true, and_self]
  have haction (T : ℝ) :
      (∫ t in 0..T, (A (x t) (v t)).2) =
        ∫ t in 0..T, (2 * c + resolvedRayError k m Ω (x t)) * v t := by
    apply intervalIntegral.integral_congr_ae
    exact hvσ.mono fun t ht _ ↦ by rw [hfield _ (hxK t), ht]
  simpa only [haction] using geometry.classTwo_growth hpath hphase hk hm hkh hp hδ hw hc

namespace GraphJoinFailureSequence

variable {δ h₀ c₀ c₁ a outer : ℝ} {houter : 0 < outer} {rate : ℝ × ℝ} {L₁ L₂ : ℝ}
  {Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space}
  {F : ℝ → AdjointProfiles 3 (2 * Real.pi)}
  {g : ℝ → ℝ → ℝ → Fin 3 → Fin 3 → Space → ℝ}
  (S : GraphJoinFailureSequence δ h₀ c₀ c₁ a outer houter rate L₁ L₂ Bcomp F g)

local notation "e" => (fun x : ↥(Carrier outer) ↦ graphJoinCarrierChart x.val)

/-- Step 1 of the proof of Proposition 8.1 and the end of this proof. Identify the zero-face mass
with the sum of the two low-frequency copies. Their localized stationarity and class (ii) geometry
remove the zero-magnitude tube requirement. A band cutoff equal to one at zero also removes the
common corner. -/
theorem sign_measures_eq_zero_of_band_exhaustion_and_zero_magnitude_transport
    {φ : ℝ → ℝ≥0} (hφ : Measurable φ) (hφ₀ : φ 0 = 1)
    (hband : S.logFaceBandMeasure φ = 0)
    (hfin : ∀ j, S.logFaceFiniteMeasure (logFaceMagnitudeCutoff j) = 0)
    {k m : TorusRayPhase Space → ℝ} {Ω : ℝ × ℝ} {w : ℝ}
    {ν : Bool → Measure Ray}
    (hmass : ν true + ν false =
      ((S.μPlus + S.μMinus).restrict (graphJoinZeroMagnitudeFace outer)).map e)
    (hk : ∀ q ∈ graphJoinZeroMagnitudeStates outer, ContDiffAt ℝ 2 k (resolvedRayUnit q))
    (hm : ∀ q ∈ graphJoinZeroMagnitudeStates outer, ContDiffAt ℝ 2 m (resolvedRayUnit q))
    (hkh : torus_ray_pos_homogeneous k)
    (hp : ∀ q ∈ graphJoinZeroMagnitudeStates outer, 0 < k (resolvedRayUnit q))
    (hδ : δ < 1) (hw : 1 ≤ w) (hc : 3 / 4 ≤ S.cStar)
    {orientation : ResolvedRayOrientation (graphJoinZeroMagnitudeStates outer)
      (resolvedRayVelocity k m Ω δ) w}
    (geometry : ResolvedRayWeightedGeometry orientation w)
    (hweak : ∀ (s : Bool) (f : Ray → ℝ), ContDiff ℝ ∞ f →
      let σ := if s then w else -w
      (∫ q, fderiv ℝ f q (resolvedRayVelocity k m Ω δ q σ) +
        ((2 * S.cStar + resolvedRayError k m Ω q) * σ) * f q ∂ν s) = 0)
    (hscale : ∀ x ∈ graphJoinEndFaceSet outer φ, x.val.2.2.2.1 = 1 → x.val.2.2.2.2 ≠ 0 →
      ∃ D ∈ 𝓝[graphJoinFaceSet outer] x, Nonempty (GraphJoinRayTube outer S.μPlus S.μMinus D)) :
    S.μPlus = 0 ∧ S.μMinus = 0 := by
  have := S.isFiniteMeasure_plus
  have := S.isFiniteMeasure_minus
  let K := graphJoinZeroMagnitudeStates outer
  let μ := (S.μPlus + S.μMinus).restrict (graphJoinZeroMagnitudeFace outer)
  have he : Measurable e := graphJoinCarrierChart.continuous.measurable.comp measurable_subtypeVal
  have hK : IsCompact K := isCompact_torusPhaseSet.prod
    ((isCompact_closedBall _ _).prod (isCompact_singleton.prod (isCompact_sphere _ _)))
  have hrad (q : Ray) (hq : q ∈ K) : q.2.2.1 = 0 := mem_singleton_iff.mp hq.2.2.1
  have hphase : K ⊆ resolvedRayPhaseSet := by
    intro q hq
    exact ⟨hq.1, (hrad q hq).ge, mem_sphere_zero_iff_norm.mp hq.2.2.2⟩
  have hface : MeasurableSet (graphJoinZeroMagnitudeFace outer) :=
    (measurableSet_eq_fun measurable_carrier_l measurable_const).inter
      (measurableSet_eq_fun measurable_carrier_u measurable_const)
  have hae : ∀ᵐ q ∂μ.map e, q ∈ K := by
    apply (ae_map_iff he.aemeasurable hK.isClosed.measurableSet).mpr
    apply (ae_restrict_iff' hface).mpr
    filter_upwards [S.ae_unit_direction_sign] with x hdir hx
    have hcarrier : x.val ∈ weylPhaseTorus ×ˢ
        (closedBall (0 : Space) (outer + 1) ×ˢ
          (closedBall (0 : Space) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))) := x.property
    change graphJoinCarrierChart x.val ∈ K
    rw [graphJoinCarrierChart_apply]
    exact ⟨graph_join_carrier_chart_phase_mem x, hcarrier.2.1,
      mem_singleton_iff.mpr hx.1, mem_sphere_zero_iff_norm.mpr hdir⟩
  have hν : (∀ᵐ q ∂ν true, q ∈ K) ∧ (∀ᵐ q ∂ν false, q ∈ K) := by
    apply ae_add_measure_iff.mp
    rw [hmass]
    exact hae
  have hνzero (s : Bool) : ν s = 0 := by
    have hle : ν s ≤ μ.map e := by
      change ν s ≤ ((S.μPlus + S.μMinus).restrict (graphJoinZeroMagnitudeFace outer)).map e
      rw [← hmass]
      cases s
      · exact Measure.le_add_left le_rfl
      · exact Measure.le_add_right le_rfl
    let instLogFaceEndTubesMap : IsFiniteMeasure (μ.map e) := μ.isFiniteMeasure_map e
    let instLogFaceEndTubesSheet : IsFiniteMeasure (ν s) :=
      isFiniteMeasure_of_le (μ.map e) hle
    have hsupport : ∀ᵐ q ∂ν s, q ∈ K := by
      cases s
      · exact hν.2
      · exact hν.1
    have hsign : (if s then w else -w) = w ∨ (if s then w else -w) = -w := by
      cases s
      · exact Or.inr rfl
      · exact Or.inl rfl
    exact measure_eq_zero_of_resolved_zero_magnitude_stationarity hK hphase hrad hsupport
      hk hm hkh hp hδ hw hc hsign geometry (hweak s)
  have hzero : (S.μPlus + S.μMinus) (graphJoinZeroMagnitudeFace outer) = 0 := by
    apply Measure.restrict_eq_zero.mp
    apply (Measure.map_eq_zero_iff he.aemeasurable).mp
    rw [← hmass, hνzero true, hνzero false, add_zero]
  let Z := graphJoinLogExcludedSet outer φ logFaceMagnitudeCutoff
  have hZ : (S.μPlus + S.μMinus) Z = 0 := by
    refine measure_union_null (Measure.restrict_eq_zero.mp
      (S.restrict_eq_zero_of_logFaceBandMeasure_eq_zero hφ hband)) (measure_iUnion_null ?_)
    exact fun j ↦ Measure.restrict_eq_zero.mp (S.restrict_eq_zero_of_logFaceFiniteMeasure_eq_zero
      (isMagnitudeIntervalCutoff_logFaceMagnitudeCutoff j).measurable (hfin j))
  refine graph_join_sign_measures_eq_zero_of_null S.ae_faces_sign
    (measure_union_null hZ hzero) ?_ ?_ ?_
  · intro x hx hu hl
    have hxZ : x ∈ graphJoinFaceSet outer \ Z := ⟨hx.1, fun hz ↦ hx.2 (Or.inl hz)⟩
    obtain ⟨D, hD, hTube⟩ := hscale x (diff_excluded_subset_endFaceSet outer φ hxZ) hu hl
    exact ⟨D, nhdsWithin_mono x sdiff_subset hD, hTube⟩
  · intro x hx hu hl
    have hφx : φ x.val.2.2.2.2 = 1 := by rw [hl, hφ₀]
    exact (hx.2 (Or.inl (Or.inl ⟨hφx, hu⟩))).elim
  · intro x hx hl hu
    have hcarrier : x.val ∈ weylPhaseTorus ×ˢ
        (closedBall (0 : Space) (outer + 1) ×ˢ
          (closedBall (0 : Space) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))) := x.property
    have huIcc := hcarrier.2.2.2.1
    have hlt : x.val.2.2.2.1 < 1 := lt_of_le_of_ne huIcc.2 hu
    by_cases h0 : x.val.2.2.2.1 = 0
    · exact (hx.2 (Or.inr ⟨hl, h0⟩)).elim
    · have hpos : 0 < x.val.2.2.2.1 := lt_of_le_of_ne huIcc.1 (Ne.symm h0)
      have hopen : x ∈ graphJoinOpenMagnitudeFace outer := ⟨⟨hpos, hlt⟩, ⟨hl, hlt⟩⟩
      exact (hx.2 (Or.inl (Or.inr
        (graphJoinOpenMagnitudeFace_subset_iUnion_excluded outer hopen)))).elim

end GraphJoinFailureSequence

end NLW
