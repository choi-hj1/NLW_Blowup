module

public import NLW.Acoustic.GraphBasicStationarity
public import NLW.Acoustic.GraphJoinVanishingAssembly

/-! # Basic graph-join face exclusion

The basic extraction supplies a signed current on the two frequency faces.
On a positively rescaled logarithmic slice, the signed weak law can be tested
directly against the two sign measures. The resulting exclusion can be
combined with ray tubes at the remaining face points.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ContDiff ENNReal InnerProductSpace NNReal Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "CT" => ScalarCoordinates 3
local notation "Ray" => (Fin 11 → ℝ)
local notation "Carrier" o => weylPolynomialTestSet (o + 1) (closedBall (0 : Space) 1)

private theorem graph_join_basic_ae_unit_direction
    {outer : ℝ} {μ : Fin 4 → Measure (Carrier outer)}
    {p m : Measure (Carrier outer)}
    (hfin : ∀ j, IsFiniteMeasure (μ j))
    (hsum : p + m = (1 / 2 : ℝ≥0) • (μ 0 + μ 1))
    {B : WeylPhaseAmbient × Space → Space →L[ℝ] Space} {χ : Space → ℝ}
    {phase : ℕ → ℝ → WeylPhaseAmbient} {H N : ℕ → ℝ → ℝ}
    {Z Y : ℕ → ST → ℂ}
    (hpair : ∀ j {Q : WeylTestAmbient → ℝ}, ContDiff ℝ ∞ Q →
      Tendsto (fun n ↦ evaluatedWeylPairing (volume : Measure ℝ) B χ
        (fun d ↦ 1 - graphSourceCutoff zero_lt_one one_lt_two d) Q
        (phase n) (H n) (N n) (weylLpPolarization (Z n) (Y n) j)) atTop
        (𝓝 (∫ x : Carrier outer, Q x ∂μ j))) :
    ∀ᵐ x ∂(p + m), ‖x.val.2.2.1‖ = 1 := by
  have hρ₀ : (1 - graphSourceCutoff zero_lt_one one_lt_two (0 : Space) : ℝ) = 0 := by
    obtain ⟨_, _, _, _, h⟩ :=
      graph_source_cutoff_spec (zero_lt_one : (0 : ℝ) < 1) one_lt_two
    rw [h _ (mem_closedBall_self zero_le_one), sub_self]
  have hdir (j : Fin 4) : ∀ᵐ x ∂μ j, ‖x.val.2.2.1‖ = 1 := by
    let instGraphJoinBasicVanishingDiagonalFinite : IsFiniteMeasure (μ j) := hfin j
    exact ae_norm_direction_eq_one_of_evaluatedWeyl_limit (μ j) hρ₀
      (fun {_} hQ ↦ hpair j hQ)
  rw [hsum]
  exact Measure.ae_smul_measure (ae_add_measure_iff.mpr ⟨hdir 0, hdir 1⟩) _

/-- Lemma 8.5, for the basic sequences of Section 8.11: the basic displacement and saturated
velocity have signed pairing limits with unit directions on the two frequency faces.
-/
theorem exists_graph_join_basic_signed_limit_on_unit_faces
    {outer δ : ℝ} (ho : 0 < outer) (hδ : 0 ≤ δ)
    {h : ℕ → ℝ} (hh : ∀ n, h n ∈ Ioc (0 : ℝ) 1) (hh₀ : Tendsto h atTop (𝓝 0))
    {v : ℕ → CT → ℂ} (hv : ∀ n, IsAdjointTest (graphJoinTestBall outer) (v n))
    (hb : ∀ n, adjointBracketNorm (v n) = 1)
    (hz : Tendsto (fun n ↦ scalarL2Norm (v n)) atTop (𝓝 0))
    {D : ℕ → Fin 3 → CT → ℝ} (hD : ∀ n i, ContDiff ℝ ∞ (D n i))
    (rate : ℝ × ℝ) (L₁ L₂ : ℝ)
    {B : WeylPhaseAmbient × Space → Space →L[ℝ] Space} {κ : ℝ}
    (hκ : 0 < κ) (hB : ContDiff ℝ ∞ B)
    (hell : ∀ p ∈ weylPhaseTorus, ∀ y x, κ * ‖x‖ ^ 2 ≤ inner ℝ x (B (p, y) x)) :
    let H n := carrierScale (h n) δ
    let Z n (z : ST) := scalarBracketFrequency z.2 • scalarSpatialFourier (v n) z
    let T n := scalarSpatialFourier (scalarTransport (D n) (v n))
    let Y n (z : ST) :=
      carrierP (fun t ↦ Real.smoothTransition (t - 1)) (H n z.1) z.2 • T n z
    (∃ M, ∀ n, lpNorm (fun z : ST ↦ carrierR (H n z.1)
      (adjointAngularFrequency z.2) • T n z) 2 ((volume : Measure ℝ).prod volume) ≤ M) →
    ∃ (σ : ℕ → ℕ) (μ : Fin 4 → Measure (Carrier outer)) (p m : Measure (Carrier outer)),
      StrictMono σ ∧ (∀ j, IsFiniteMeasure (μ j)) ∧ IsFiniteMeasure p ∧ IsFiniteMeasure m ∧
      p + m = (1 / 2 : ℝ≥0) • (μ 0 + μ 1) ∧ 0 < p.real univ + m.real univ ∧
      (∀ A, p.real A - m.real A = -((weylMatrixMeasure μ A) 0 1).im) ∧
      (∀ᵐ x ∂(p + m), ‖x.val.2.2.1‖ = 1 ∧
        (x.val.2.2.2.2 = 0 ∨ x.val.2.2.2.1 = 1)) ∧
      ∀ j {Q : WeylTestAmbient → ℝ}, ContDiff ℝ ∞ Q →
        Tendsto (fun n ↦ evaluatedWeylPairing (volume : Measure ℝ) B
          (graphSourceCutoff ho (lt_add_one outer))
          (fun d ↦ 1 - graphSourceCutoff zero_lt_one one_lt_two d) Q
          (graphJoinLargeRebasedPhase rate L₁ L₂ 0) (H (σ n))
          (fun a ↦ max 1 (Real.log (1 / H (σ n) a)))
          (weylLpPolarization (Z (σ n)) (Y (σ n)) j)) atTop
          (𝓝 (∫ x : Carrier outer, Q x ∂μ j)) := by
  intro H Z T Y hsat
  have hlim := exists_graph_join_basic_signed_limit ho hδ hh hh₀ hv hb hz hD
    rate L₁ L₂ hκ hB hell hsat
  have hzero (n : ℕ) (a : ℝ) (ha : a ≤ 0) (ξ : Space) :
      Z n (a, ξ) = 0 ∧ Y n (a, ξ) = 0 :=
    graph_join_basic_signed_fields_zero_before (hv n) (hD n) (H n) ha ξ
  obtain ⟨σ, μ, E, p, m, hσ, hE, hfin, _, _, _, hpair, hp, hm, hsum, hmass, hdiff, _, hfaces⟩ :=
    GraphJoinMetricSignedLimit.exists_forward_two_scale_support hδ (fun n ↦ (hh n).1) hh₀
      (fun n a ha ξ ↦ (hzero n a ha ξ).1) (fun n a ha ξ ↦ (hzero n a ha ξ).2) hlim
  have hdir := graph_join_basic_ae_unit_direction hfin hsum (fun j {_} hQ ↦ hpair j hQ)
  exact ⟨σ, μ, p, m, hσ, hfin, hp, hm, hsum, hmass.symm ▸ half_pos hE, hdiff,
    hdir.and hfaces, fun j {_} hQ ↦ hpair j hQ⟩

private theorem graph_join_basic_affine_readout
    (a : ℝ →ᵃ[ℝ] (Ray × ℝ)) (d : Ray →L[ℝ] ℝ) (r w : ℝ) :
    d (a w).1 + (a w).2 * r =
      (d (a 0).1 + (a 0).2 * r) +
        w * ((d (a 1).1 + (a 1).2 * r) - (d (a 0).1 + (a 0).2 * r)) := by
  have hw : AffineMap.lineMap (0 : ℝ) 1 w = w := by
    rw [AffineMap.lineMap_apply_ring', sub_zero, mul_one, add_zero]
  have ha : a w = w • (a 1 - a 0) + a 0 := calc
    a w = a (AffineMap.lineMap (0 : ℝ) 1 w) := congrArg (fun t ↦ a t) hw.symm
    _ = w • (a 1 - a 0) + a 0 := by
      rw [AffineMap.apply_lineMap, AffineMap.lineMap_apply_module']
  rw [ha]
  simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
    Prod.smul_fst, Prod.smul_snd, map_add, map_sub, map_smul, smul_eq_mul]
  ring

private theorem graph_join_basic_stationary_of_signed_current
    {ν νP νM : Measure Ray} [IsFiniteMeasure ν]
    {K : Set Ray} (hK : IsCompact K) (hsupp : ∀ᵐ x ∂ν, x ∈ K)
    {A : Ray → ℝ →ᵃ[ℝ] (Ray × ℝ)}
    (hA : Continuous (fun z : Ray × ℝ ↦ A z.1 z.2))
    {u : Ray → ℝ} (hu : Measurable u) (hu₁ : ∀ x, |u x| ≤ 1)
    (hcurrent : ∀ g : Ray → ℝ, Integrable g ν →
      (∫ x, g x ∂νP) - (∫ x, g x ∂νM) = ∫ x, u x * g x ∂ν) :
    let L (f : Ray → ℝ) (x : Ray) (w : ℝ) :=
      fderiv ℝ f x (A x w).1 + (A x w).2 * f x
    (∀ f, ContDiff ℝ ∞ f →
      (∫ x, L f x 0 ∂ν) +
        ((∫ x, (L f x 1 - L f x 0) ∂νP) -
          (∫ x, (L f x 1 - L f x 0) ∂νM)) = 0) →
    ∀ f, ContDiff ℝ ∞ f → (∫ x, L f x (u x) ∂ν) = 0 := by
  intro L hweak f hf
  have hcont (w : ℝ) : Continuous (fun x ↦ L f x w) := by
    have hi : Continuous (fun x : Ray ↦ (x, w)) :=
      continuous_id.prodMk continuous_const
    have hw : Continuous (fun x : Ray ↦ A x w) := hA.comp hi
    exact ((hf.continuous_fderiv (by simp)).clm_apply hw.fst).add (hw.snd.mul hf.continuous)
  let F (x : Ray) := L f x 0
  let G (x : Ray) := L f x 1 - L f x 0
  have hrestrict : ν.restrict K = ν := Measure.restrict_eq_self_of_ae_mem hsupp
  have hF : Integrable F ν := by
    have h : Integrable F (ν.restrict K) :=
      (hcont 0).continuousOn.integrableOn_compact hK
    rwa [hrestrict] at h
  have hG : Integrable G ν := by
    have h : Integrable G (ν.restrict K) :=
      ((hcont 1).sub (hcont 0)).continuousOn.integrableOn_compact hK
    rwa [hrestrict] at h
  have hbound : ∀ᵐ x ∂ν, ‖u x‖ ≤ 1 :=
    .of_forall fun x ↦ by simpa only [Real.norm_eq_abs] using hu₁ x
  have huG : Integrable (fun x ↦ u x * G x) ν :=
    hG.bdd_mul hu.aestronglyMeasurable hbound
  calc
    (∫ x, L f x (u x) ∂ν) = ∫ x, F x + u x * G x ∂ν := by
      apply integral_congr_ae
      exact .of_forall fun x ↦
        graph_join_basic_affine_readout (A x) (fderiv ℝ f x) (f x) (u x)
    _ = (∫ x, F x ∂ν) + ((∫ x, G x ∂νP) - (∫ x, G x ∂νM)) := by
      rw [integral_add hF huG, ← hcurrent G hG]
    _ = 0 := hweak f hf

/-- Section 8.10, steps 1 and 2 of the proof of Proposition 8.1: on a positive logarithmic slice,
the weak law for the sum and difference of the signs gives the controlled stationary law. The unit
band uses magnitude one in the rescaling map. -/
theorem graph_join_basic_log_face_eq_zero_of_signed_weak_law
    {outer δ c : ℝ} {p m : Measure (Carrier outer)} [IsFiniteMeasure p] [IsFiniteMeasure m]
    (hdir : ∀ᵐ x ∂(p + m), ‖x.val.2.2.1‖ = 1)
    {s : Set (Carrier outer)} (hs : MeasurableSet s)
    {g : ↥(Carrier outer) → Ray} (hg : Measurable g)
    {φ : ↥(Carrier outer) → ℝ≥0} (hφ : Measurable φ) (hφ₁ : ∀ x, φ x ≤ 1)
    {K : Set Ray} (hK : IsCompact K)
    (hKface : ∀ x ∈ s, ‖x.val.2.2.1‖ = 1 → φ x ≠ 0 → g x ∈ K)
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {b : P × (TorusPhase × Space) → Space →L[ℝ] Space}
    {B : P × (TorusPhase × Space) → Space}
    (p₀ : P) (Ω : ℝ × ℝ) (hb : ContDiff ℝ 1 b) (hB : ContDiff ℝ 1 B)
    {κ Cp M : ℝ} (hκ : 0 < κ) (hmag : ∀ x ∈ K, x 10 / κ ∈ Icc 1 Cp)
    (hpos : ∀ x ∈ K, 0 < ⟪b (p₀, (logFaceRayToResolved x).1, (logFaceRayToResolved x).2.1)
      (logFaceRayToResolved x).2.2.2, (logFaceRayToResolved x).2.2.2⟫_ℝ)
    (hc : 0 < 2 * c - δ) {S : Set (TorusRayPhase Space)} :
    let k := graphJoinLimitMagnitude b p₀
    let mom := graphJoinLimitMomentum B p₀
    let A := logFaceRayField k mom Ω δ c
    let Φ := logFaceRayToTorus k
    let ν := logFaceRescaledMeasure (p + m) s g φ
    let νP := logFaceRescaledMeasure p s g φ
    let νM := logFaceRescaledMeasure m s g φ
    let L (f : Ray → ℝ) (x : Ray) (w : ℝ) :=
      fderiv ℝ f x (A x w).1 + (A x w).2 * f x
    Continuous (fun z : Ray × ℝ ↦ A z.1 z.2) →
    MapsTo Φ K S →
    torusBandPathGeometry S (fun q ↦ k q / κ) (torusRayVelocity k mom Ω δ) M →
    (∀ (C : ℝ≥0) (x : ℝ → Ray) (w : ℝ → ℝ),
      LipschitzWith C x → MapsTo x univ K → Measurable w →
      (∀ᵐ t ∂volume, |w t| ≤ 1 ∧ HasDerivAt x (A (x t) (w t)).1 t) →
      rayFixedSignAbove ((fun q ↦ k q / κ) ∘ (Φ ∘ x)) w M) →
    (∀ f, ContDiff ℝ ∞ f →
      (∫ x, L f x 0 ∂ν) +
        ((∫ x, (L f x 1 - L f x 0) ∂νP) -
          (∫ x, (L f x 1 - L f x 0) ∂νM)) = 0) →
    ν = 0 := by
  intro k mom A Φ ν νP νM L hA hS geo hsign hweak
  let instGraphJoinBasicVanishingRescaledFinite : IsFiniteMeasure ν :=
    isFiniteMeasure_logFaceRescaledMeasure s g hφ₁
  have hsupp : ∀ᵐ x ∂ν, x ∈ K := by
    change ∀ᵐ x ∂logFaceRescaledMeasure (p + m) s g φ, x ∈ K
    unfold logFaceRescaledMeasure
    refine (ae_map_iff hg.aemeasurable hK.isClosed.measurableSet).mpr ?_
    rw [ae_withDensity_iff hφ.coe_nnreal_ennreal, ae_restrict_iff' hs]
    exact hdir.mono fun x hx hxS hxφ ↦ hKface x hxS hx (ENNReal.coe_ne_zero.mp hxφ)
  obtain ⟨u, hu, hu₁, hcurrent⟩ := exists_logFaceRescaled_current_control p m s hg hφ₁
  have hstat : ∀ f : Ray → ℝ, ContDiff ℝ ∞ f → (∫ x, L f x (u x) ∂ν) = 0 :=
    graph_join_basic_stationary_of_signed_current (νP := νP) (νM := νM)
      (A := A) hK hsupp hA hu hu₁ hcurrent hweak
  exact graph_join_log_face_measure_eq_zero_of_path_geometry (μ := ν) p₀ Ω δ c hK hκ hmag
    hb hB hpos hA hc hu.aemeasurable (hsupp.and (.of_forall hu₁)) hstat hS geo hsign

/-- Steps 1 and 2 of the proof of Proposition 8.1, for the basic sequences of Section 8.11: the band
and positive finite slices remove their cutoff-one sets from the basic signed trace. With a band
cutoff equal to one at zero, the remaining tube hypotheses concern the positive scale face and the
end of the finite logarithmic face. -/
theorem graph_join_basic_trace_eq_zero_of_band_and_exhaustion
    {outer : ℝ} {μ : Fin 4 → Measure (Carrier outer)}
    {p m : Measure (Carrier outer)} [IsFiniteMeasure p] [IsFiniteMeasure m]
    (hsum : p + m = (1 / 2 : ℝ≥0) • (μ 0 + μ 1))
    (hfaces : ∀ᵐ x ∂(p + m), x.val.2.2.2.2 = 0 ∨ x.val.2.2.2.1 = 1)
    {φ : ℝ → ℝ≥0} (hφ : Measurable φ) (hφ₀ : φ 0 = 1)
    (hband : logFaceRescaledMeasure (p + m) (graphJoinInfiniteFrequencyFace outer)
      (fun x ↦ graphJoinRayCoordinates (fun _ ↦ 1) x.val)
      (fun x ↦ φ x.val.2.2.2.2) = 0)
    (hfin : ∀ j : ℕ, logFaceRescaledMeasure (p + m) (graphJoinFiniteLogFace outer)
      (fun x ↦ graphJoinRayCoordinates graphJoinCompactMagnitude x.val)
      (fun x ↦ logFaceMagnitudeCutoff j x.val.2.2.2.1) = 0)
    (hscale : ∀ x ∈ graphJoinEndFaceSet outer φ,
      x.val.2.2.2.1 = 1 → x.val.2.2.2.2 ≠ 0 →
      ∃ D ∈ 𝓝[graphJoinFaceSet outer] x, Nonempty (GraphJoinRayTube outer p m D))
    (hends : ∀ x ∈ graphJoinEndFaceSet outer φ,
      x.val.2.2.2.2 = 0 → x.val.2.2.2.1 ≠ 1 → x.val.2.2.2.1 ∉ Ioo (0 : ℝ) 1 →
      ∃ D ∈ 𝓝[graphJoinEndFaceSet outer φ] x, Nonempty (GraphJoinRayTube outer p m D)) :
    μ 0 + μ 1 = 0 := by
  let Z := graphJoinLogExcludedSet outer φ logFaceMagnitudeCutoff
  have hb : (p + m) ({x | φ x.val.2.2.2.2 = 1} ∩ graphJoinInfiniteFrequencyFace outer) = 0 :=
    measure_inter_eq_zero_of_logFaceRescaledMeasure_eq_zero
      (measurableSet_eq_fun (hφ.comp measurable_carrier_l) measurable_const)
      ((measurable_graphJoinRayCoordinates measurable_const).comp measurable_subtypeVal)
      (fun _ hx ↦ hx) hband
  have hf (j : ℕ) : (p + m)
      ({x | logFaceMagnitudeCutoff j x.val.2.2.2.1 = 1} ∩ graphJoinFiniteLogFace outer) = 0 :=
    measure_inter_eq_zero_of_logFaceRescaledMeasure_eq_zero
      (measurableSet_eq_fun ((isMagnitudeIntervalCutoff_logFaceMagnitudeCutoff j).measurable.comp
        measurable_carrier_u) measurable_const)
      ((measurable_graphJoinRayCoordinates measurable_graphJoinCompactMagnitude).comp measurable_subtypeVal)
      (fun _ hx ↦ hx) (hfin j)
  have hZ : (p + m) Z = 0 := measure_union_null hb (measure_iUnion_null hf)
  have hr : (p + m).restrict Z = 0 := Measure.restrict_eq_zero.mpr hZ
  have hlog : logFaceRescaledMeasure (p + m) Z id (fun _ ↦ (1 : ℝ≥0)) = 0 := by
    rw [logFaceRescaledMeasure, hr, withDensity_zero_left, Measure.map_zero]
  have hclose := graph_join_basic_trace_eq_zero_of_faces (outer := outer) hsum hfaces
    (z := univ) MeasurableSet.univ measurable_id (fun _ _ ↦ rfl) hlog
  rw [univ_inter] at hclose
  refine hclose ?_ ?_ ?_
  · intro x hx hu hl
    obtain ⟨D, hD, hTube⟩ := hscale x (diff_excluded_subset_endFaceSet outer φ hx) hu hl
    exact ⟨D, nhdsWithin_mono x sdiff_subset hD, hTube⟩
  · intro x hx hu hl
    have hφx : φ x.val.2.2.2.2 = 1 := by rw [hl, hφ₀]
    have hz : x ∈ Z := Or.inl ⟨hφx, hu⟩
    exact (hx.2 hz).elim
  · intro x hx hl hu
    have hx' := diff_excluded_subset_endFaceSet outer φ hx
    obtain ⟨D, hD, hTube⟩ := hends x hx' hl hu (not_mem_Ioo_of_mem_endFaceSet hx' hl hu)
    exact ⟨D, nhdsWithin_mono x (diff_excluded_subset_endFaceSet outer φ) hD, hTube⟩

/-- Lemma 8.5, for the basic sequences of Section 8.11: the second diagonal measure of the unsigned
basic extraction vanishes by the constant-symbol readout. -/
theorem graph_join_basic_unsigned_second_diagonal_eq_zero
    {outer : ℝ} {η : Fin 4 → Measure (Carrier outer)} [IsFiniteMeasure (η 1)]
    {B : WeylPhaseAmbient × Space → Space →L[ℝ] Space} {χ ρ : Space → ℝ}
    {phase : ℕ → ℝ → WeylPhaseAmbient} {H N : ℕ → ℝ → ℝ} {Z : ℕ → ST → ℂ}
    (h : Tendsto (fun n ↦ evaluatedWeylPairing (volume : Measure ℝ) B χ ρ (fun _ ↦ 1)
      (phase n) (H n) (N n) (weylLpPolarization (Z n) 0 1)) atTop (𝓝 ((η 1).real univ))) :
    η 1 = 0 := by
  let P (n : ℕ) (u : ST → ℂ) :=
    evaluatedWeylPairing (volume : Measure ℝ) B χ ρ (fun _ ↦ 1) (phase n) (H n) (N n) u
  change Tendsto (fun n ↦ P n 0) atTop (𝓝 ((η 1).real univ)) at h
  have hzero (n : ℕ) : P n 0 = 0 := by
    simp only [P, evaluatedWeylPairing, Pi.zero_apply, map_zero, mul_zero, integral_zero,
      Complex.zero_re]
  simp only [hzero] at h
  have hmass := tendsto_nhds_unique h tendsto_const_nhds
  exact Measure.measure_univ_eq_zero.mp
    ((measureReal_eq_zero_iff (measure_ne_top (η 1) univ)).mp hmass)

end NLW
