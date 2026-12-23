module

public import NLW.Acoustic.LogFaceEndTubes
import all NLW.Scalar.WeylPolynomialTests

/-! # Signed sheet measures and weak transport on the zero-magnitude face

Lemma 8.11 and step 1 of the proof of Proposition 8.1. On the zero-magnitude face
`graphJoinZeroMagnitudeFace outer` (`l = 0`, `u = 0`), the unit direction stays part of the resolved
ray state.

* `GraphJoinFailureSequence.zeroMagnitudeSheetMeasure`: the two actual signed
  sheet measures obtained by restricting `S.μPlus` and `S.μMinus` to the
  zero-magnitude face and pushing forward along `graphJoinCarrierChart`.
* `GraphJoinFailureSequence.zeroMagnitudeSheetMeasure_add`: discharges `hmass`
  unconditionally for these sheet measures.
* `GraphJoinFailureSequence.ae_mem_zeroMagnitudeSheetMeasure`: both sheets are
  supported on the compact resolved state set `graphJoinZeroMagnitudeStates`.
* `resolvedRayBlowDown_of_mem_zeroMagnitudeStates` and
  `resolvedRayVelocity_zero_magnitude_radial_eq_zero`: blowdown and tangency of
  the resolved ray field on the zero-magnitude face.
* `GraphJoinFailureSequence.zeroMagnitudeSheetMeasure_weak_of_radian_balance`:
  discharges `hweak` for each actual sheet measure from the radian sign-pairing
  limits `S.tendsto_radian_sign_pairings` and localized zero-magnitude balances.
* `GraphJoinFailureSequence.sign_measures_eq_zero_of_band_exhaustion_and_radian_sheet_balance`:
  restates `sign_measures_eq_zero_of_band_exhaustion_and_zero_magnitude_transport`
  with `hmass` and `hweak` discharged.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace NNReal Topology

namespace NLW

local notation "Carrier" r => weylPolynomialTestSet (r + 1) (closedBall (0 : Space) 1)
local notation "Ray" => ResolvedRayPhase Space

/-- The zero-magnitude face `{l = 0, u = 0}` is measurable in the carrier. -/
theorem measurableSet_graphJoinZeroMagnitudeFace (outer : ℝ) :
    MeasurableSet (graphJoinZeroMagnitudeFace outer) :=
  (measurableSet_eq_fun measurable_carrier_l measurable_const).inter
    (measurableSet_eq_fun measurable_carrier_u measurable_const)

/-- The resolved zero-magnitude state set is compact. -/
theorem isCompact_graphJoinZeroMagnitudeStates (outer : ℝ) :
    IsCompact (graphJoinZeroMagnitudeStates outer) :=
  isCompact_torusPhaseSet.prod
    ((isCompact_closedBall _ _).prod (isCompact_singleton.prod (isCompact_sphere _ _)))

/-- Blowdown of a zero-magnitude resolved state collapses the covector to zero. -/
theorem resolvedRayBlowDown_of_mem_zeroMagnitudeStates {outer : ℝ} {q : Ray}
    (hq : q ∈ graphJoinZeroMagnitudeStates outer) :
    resolvedRayBlowDown q = (q.1, q.2.1, (0 : Space)) := by
  change (q.1, q.2.1, q.2.2.1 • q.2.2.2) = (q.1, q.2.1, (0 : Space))
  rw [mem_singleton_iff.mp hq.2.2.1, zero_smul]

/-- The resolved ray velocity is tangent to the zero-magnitude face for every control. -/
theorem resolvedRayVelocity_zero_magnitude_radial_eq_zero {outer : ℝ}
    (k m : TorusRayPhase Space → ℝ) (Ω : ℝ × ℝ) (δ σ : ℝ)
    {q : Ray} (hq : q ∈ graphJoinZeroMagnitudeStates outer) :
    (resolvedRayVelocity k m Ω δ q σ).2.2.1 = 0 :=
  resolved_rayVelocity_radial_eq_zero Ω δ σ q (mem_singleton_iff.mp hq.2.2.1)

namespace GraphJoinFailureSequence

variable {δ h₀ c₀ c₁ a outer : ℝ} {houter : 0 < outer} {rate : ℝ × ℝ} {L₁ L₂ : ℝ}
  {Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space}
  {F : ℝ → AdjointProfiles 3 (2 * Real.pi)}
  {g : ℝ → ℝ → ℝ → Fin 3 → Fin 3 → Space → ℝ}
  (S : GraphJoinFailureSequence δ h₀ c₀ c₁ a outer houter rate L₁ L₂ Bcomp F g)

local notation "e" => (fun x : ↥(Carrier outer) ↦ graphJoinCarrierChart x.val)

/-- The actual signed sheet measure on the resolved zero-magnitude face for the
positive (`true`) or negative (`false`) sign of the failure sequence. -/
@[expose] def zeroMagnitudeSheetMeasure (s : Bool) : Measure Ray :=
  ((if s then S.μPlus else S.μMinus).restrict (graphJoinZeroMagnitudeFace outer)).map e

/-- Each zero-magnitude sheet measure is finite. -/
theorem isFiniteMeasure_zeroMagnitudeSheetMeasure (s : Bool) :
    IsFiniteMeasure (S.zeroMagnitudeSheetMeasure s) := by
  have := S.isFiniteMeasure_plus
  have := S.isFiniteMeasure_minus
  cases s
  · change IsFiniteMeasure ((S.μMinus.restrict (graphJoinZeroMagnitudeFace outer)).map e)
    infer_instance
  · change IsFiniteMeasure ((S.μPlus.restrict (graphJoinZeroMagnitudeFace outer)).map e)
    infer_instance

/-- The sum of the two actual zero-magnitude sheet measures equals the pushforward
of `(S.μPlus + S.μMinus)` restricted to the zero-magnitude face. This discharges
the `hmass` hypothesis of
`sign_measures_eq_zero_of_band_exhaustion_and_zero_magnitude_transport`. -/
theorem zeroMagnitudeSheetMeasure_add :
    S.zeroMagnitudeSheetMeasure true + S.zeroMagnitudeSheetMeasure false =
      ((S.μPlus + S.μMinus).restrict (graphJoinZeroMagnitudeFace outer)).map e := by
  have he : Measurable e :=
    graphJoinCarrierChart.continuous.measurable.comp measurable_subtypeVal
  simp only [zeroMagnitudeSheetMeasure, ite_true, Bool.false_eq_true, ite_false,
    Measure.restrict_add, Measure.map_add _ _ he]

/-- Each actual zero-magnitude sheet measure is supported on the compact set
`graphJoinZeroMagnitudeStates outer`. -/
theorem ae_mem_zeroMagnitudeSheetMeasure (s : Bool) :
    ∀ᵐ q ∂S.zeroMagnitudeSheetMeasure s, q ∈ graphJoinZeroMagnitudeStates outer := by
  have he : Measurable e :=
    graphJoinCarrierChart.continuous.measurable.comp measurable_subtypeVal
  have hK := isCompact_graphJoinZeroMagnitudeStates outer
  have hface := measurableSet_graphJoinZeroMagnitudeFace outer
  obtain ⟨hP, hM⟩ := ae_add_measure_iff.mp S.ae_unit_direction_sign
  have hdir : ∀ᵐ x ∂(if s then S.μPlus else S.μMinus), ‖x.val.2.2.1‖ = 1 := by
    cases s
    · exact hM
    · exact hP
  change ∀ᵐ q ∂((if s then S.μPlus else S.μMinus).restrict
    (graphJoinZeroMagnitudeFace outer)).map e, q ∈ graphJoinZeroMagnitudeStates outer
  refine (ae_map_iff he.aemeasurable hK.isClosed.measurableSet).mpr ?_
  refine (ae_restrict_iff' hface).mpr ?_
  filter_upwards [hdir] with x hxdir hxface
  have hcarrier : x.val ∈ weylPhaseTorus ×ˢ
      (closedBall (0 : Space) (outer + 1) ×ˢ
        (closedBall (0 : Space) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))) := x.property
  change graphJoinCarrierChart x.val ∈ graphJoinZeroMagnitudeStates outer
  rw [graphJoinCarrierChart_apply]
  exact ⟨graph_join_carrier_chart_phase_mem x, hcarrier.2.1,
    mem_singleton_iff.mpr hxface.1, mem_sphere_zero_iff_norm.mpr hxdir⟩

/-- Integral transfer from the carrier sign measure to its zero-magnitude sheet
under dominated smooth carrier approximations. -/
theorem tendsto_zeroMagnitudeSheetMeasure_integral (s : Bool)
    {g : Ray → ℝ} (hg : Continuous g)
    {q : ℕ → WeylTestAmbient → ℝ} (hq : ∀ J, ContDiff ℝ ∞ (q J))
    {M : ↥(Carrier outer) → ℝ} (hM : Integrable M (if s then S.μPlus else S.μMinus))
    (hb : ∀ J, ∀ᵐ x ∂(if s then S.μPlus else S.μMinus), ‖q J x.val‖ ≤ M x)
    (hconv : ∀ᵐ x ∂(if s then S.μPlus else S.μMinus),
      Tendsto (fun J ↦ q J x.val) atTop
        (𝓝 ((graphJoinZeroMagnitudeFace outer).indicator (fun y ↦ g (e y)) x))) :
    Tendsto (fun J ↦ ∫ x : ↥(Carrier outer), q J x.val ∂(if s then S.μPlus else S.μMinus))
      atTop (𝓝 (∫ r, g r ∂S.zeroMagnitudeSheetMeasure s)) := by
  have he : Measurable e :=
    graphJoinCarrierChart.continuous.measurable.comp measurable_subtypeVal
  have hface := measurableSet_graphJoinZeroMagnitudeFace outer
  have hlim := tendsto_integral_of_dominated_convergence M
    (fun J ↦ ((hq J).continuous.measurable.comp measurable_subtypeVal).aestronglyMeasurable)
    hM hb hconv
  have heq : (∫ x, (graphJoinZeroMagnitudeFace outer).indicator (fun y ↦ g (e y)) x
      ∂(if s then S.μPlus else S.μMinus)) = ∫ r, g r ∂S.zeroMagnitudeSheetMeasure s := by
    rw [integral_indicator hface]
    exact (integral_map he.aemeasurable hg.aestronglyMeasurable).symm
  rwa [heq] at hlim

/-- Step 3 of the proof of Lemma 8.11. Weak stationarity of the actual sheet measure
`S.zeroMagnitudeSheetMeasure s` follows from the radian sign-pairing limits
`S.tendsto_radian_sign_pairings` and localized zero-magnitude radian balance. -/
theorem zeroMagnitudeSheetMeasure_weak_of_radian_balance
    {c : ℝ} (hc : 0 < c)
    (hell : ∀ p ∈ weylPhaseTorus, ∀ y x, c * ‖x‖ ^ 2 ≤ ⟪x, Bcomp (p, y) x⟫_ℝ)
    (hB : ContDiff ℝ ∞ Bcomp)
    {k m : TorusRayPhase Space → ℝ} {Ω : ℝ × ℝ} {w : ℝ}
    (hk : ∀ q ∈ graphJoinZeroMagnitudeStates outer, ContDiffAt ℝ 2 k (resolvedRayUnit q))
    (hm : ∀ q ∈ graphJoinZeroMagnitudeStates outer, ContDiffAt ℝ 2 m (resolvedRayUnit q))
    (hp : ∀ q ∈ graphJoinZeroMagnitudeStates outer, 0 < k (resolvedRayUnit q))
    (s : Bool) :
    let X n := (graphJoinMetricSignedPair (g (S.h (S.σ n)) (S.s (S.σ n)))
      (F (S.h (S.σ n))) δ (S.k (S.σ n)) (S.v (S.σ n))).1
    let Y n := (graphJoinSignedBracketPair (F (S.h (S.σ n))) δ
      (S.k (S.σ n)) (S.v (S.σ n))).2
    let phase n := graphJoinLargeRebasedPhase rate L₁ L₂ (S.s (S.σ n))
    let H n := carrierScale (S.k (S.σ n)) δ
    let N n t := max 1 (Real.log (1 / H n t))
    let χ := graphSourceCutoff houter (lt_add_one outer)
    let ρ := fun x ↦ 1 - graphSourceCutoff zero_lt_one one_lt_two x
    let sheet n := fun x ↦ if s then highSignPlus (X n x) (Y n x) else highSignMinus (X n x) (Y n x)
    let σ := if s then w else -w
    (∀ n, Measurable (X n) ∧ MemLp (X n) 2 ((volume : Measure ℝ).prod volume)) →
    (∀ n, Measurable (Y n) ∧ MemLp (Y n) 2 ((volume : Measure ℝ).prod volume)) →
    (∀ f : Ray → ℝ, ContDiff ℝ ∞ f →
      let G (r : Ray) := fderiv ℝ f r (resolvedRayVelocity k m Ω δ r σ) +
        ((2 * S.cStar + resolvedRayError k m Ω r) * σ) * f r
      ∃ (q : ℕ → WeylTestAmbient → ℝ) (M : ↥(Carrier outer) → ℝ)
        (ε : ℕ → ℝ) (r : ℕ → ℕ → ℝ),
        (∀ J, ContDiff ℝ ∞ (q J)) ∧
        Integrable M (if s then S.μPlus else S.μMinus) ∧
        (∀ J, ∀ᵐ x ∂(if s then S.μPlus else S.μMinus), ‖q J x.val‖ ≤ M x) ∧
        (∀ᵐ x ∂(if s then S.μPlus else S.μMinus),
          Tendsto (fun J ↦ q J x.val) atTop
            (𝓝 ((graphJoinZeroMagnitudeFace outer).indicator (fun y ↦ G (e y)) x))) ∧
        Tendsto ε atTop (𝓝 0) ∧
        (∀ J, Tendsto (r J) atTop (𝓝 0)) ∧
        (∀ J, ∀ᶠ n in atTop,
          |graphJoinEvaluatedRadianPairing Bcomp χ ρ (q J) (phase n) (H n) (N n) (sheet n)| ≤
            ε J + r J n)) →
    ∀ f : Ray → ℝ, ContDiff ℝ ∞ f →
      (∫ q, fderiv ℝ f q (resolvedRayVelocity k m Ω δ q σ) +
        ((2 * S.cStar + resolvedRayError k m Ω q) * σ) * f q ∂S.zeroMagnitudeSheetMeasure s) = 0 := by
  intro X Y phase H N χ ρ sheet σ hX hY hbal f hf
  let G (r : Ray) := fderiv ℝ f r (resolvedRayVelocity k m Ω δ r σ) +
    ((2 * S.cStar + resolvedRayError k m Ω r) * σ) * f r
  let K := graphJoinZeroMagnitudeStates outer
  have hK := isCompact_graphJoinZeroMagnitudeStates outer
  have hGcont : ContinuousOn G K := by
    intro q hq
    have hvel := (contDiffAt_resolved_rayVelocity (n := 1) Ω δ (p := (q, σ))
      (hk q hq) (hm q hq)).comp q (contDiffAt_id.prodMk (contDiffAt_const (c := σ)))
    have herr := contDiffAt_resolved_rayError (n := 1) Ω (hk q hq) (hm q hq) (hp q hq)
    have hdf := (hf.continuous_fderiv (by simp)).continuousAt.clm_apply hvel.continuousAt
    exact (hdf.add (((continuousAt_const.add herr.continuousAt).mul continuousAt_const).mul
      hf.continuous.continuousAt)).continuousWithinAt
  have hGae : AEStronglyMeasurable G (S.zeroMagnitudeSheetMeasure s) := by
    have hsupp := S.ae_mem_zeroMagnitudeSheetMeasure s
    have hrest : (S.zeroMagnitudeSheetMeasure s).restrict K = S.zeroMagnitudeSheetMeasure s :=
      Measure.restrict_eq_self_of_ae_mem hsupp
    rw [← hrest]
    exact hGcont.aestronglyMeasurable hK.isClosed.measurableSet
  obtain ⟨q, M, ε, r, hq, hM, hb, hconv, hε, hr, hbound⟩ := hbal f hf
  have hpair (J : ℕ) : Tendsto (fun n ↦
      graphJoinEvaluatedRadianPairing Bcomp χ ρ (q J) (phase n) (H n) (N n) (sheet n))
      atTop (𝓝 (∫ x : ↥(Carrier outer), q J x.val ∂(if s then S.μPlus else S.μMinus))) := by
    have hp' := S.tendsto_radian_sign_pairings hc hell hB hX hY (hq J)
    cases s
    · exact hp'.2
    · exact hp'.1
  have hJle (J : ℕ) :
      |∫ x : ↥(Carrier outer), q J x.val ∂(if s then S.μPlus else S.μMinus)| ≤ ε J := by
    have habs : Tendsto (fun n ↦
        |graphJoinEvaluatedRadianPairing Bcomp χ ρ (q J) (phase n) (H n) (N n) (sheet n)|)
        atTop (𝓝 |∫ x : ↥(Carrier outer), q J x.val ∂(if s then S.μPlus else S.μMinus)|) :=
      (hpair J).abs
    have hεlim : Tendsto (fun n ↦ ε J + r J n) atTop (𝓝 (ε J)) := by
      simpa only [add_zero] using tendsto_const_nhds.add (hr J)
    exact le_of_tendsto_of_tendsto habs hεlim (hbound J)
  have hzero : Tendsto
      (fun J ↦ ∫ x : ↥(Carrier outer), q J x.val ∂(if s then S.μPlus else S.μMinus))
      atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr <|
      squeeze_zero (fun _ ↦ norm_nonneg _) (fun J ↦ by simpa only [Real.norm_eq_abs] using hJle J) hε
  have he : Measurable e :=
    graphJoinCarrierChart.continuous.measurable.comp measurable_subtypeVal
  have hface := measurableSet_graphJoinZeroMagnitudeFace outer
  have hDCT := tendsto_integral_of_dominated_convergence M
    (fun J ↦ ((hq J).continuous.measurable.comp measurable_subtypeVal).aestronglyMeasurable)
    hM hb hconv
  have hGeq : (∫ x, (graphJoinZeroMagnitudeFace outer).indicator (fun y ↦ G (e y)) x
      ∂(if s then S.μPlus else S.μMinus)) = ∫ r, G r ∂S.zeroMagnitudeSheetMeasure s := by
    rw [integral_indicator hface]
    exact (integral_map he.aemeasurable hGae).symm
  rw [hGeq] at hDCT
  exact tendsto_nhds_unique hDCT hzero

/-- Step 1 of the proof of Proposition 8.1 and the end of this proof. Restatement of
`sign_measures_eq_zero_of_band_exhaustion_and_zero_magnitude_transport` with `hmass` discharged by
`zeroMagnitudeSheetMeasure_add` and `hweak` discharged by
`zeroMagnitudeSheetMeasure_weak_of_radian_balance`. The class-(ii) weighted orientation geometry
remains an explicit hypothesis. -/
theorem sign_measures_eq_zero_of_band_exhaustion_and_radian_sheet_balance
    {φ : ℝ → ℝ≥0} (hφ : Measurable φ) (hφ₀ : φ 0 = 1)
    (hband : S.logFaceBandMeasure φ = 0)
    (hfin : ∀ j, S.logFaceFiniteMeasure (logFaceMagnitudeCutoff j) = 0)
    {c : ℝ} (hc_ell : 0 < c)
    (hell : ∀ p ∈ weylPhaseTorus, ∀ y x, c * ‖x‖ ^ 2 ≤ ⟪x, Bcomp (p, y) x⟫_ℝ)
    (hB : ContDiff ℝ ∞ Bcomp)
    {k m : TorusRayPhase Space → ℝ} {Ω : ℝ × ℝ} {w : ℝ}
    (hk : ∀ q ∈ graphJoinZeroMagnitudeStates outer, ContDiffAt ℝ 2 k (resolvedRayUnit q))
    (hm : ∀ q ∈ graphJoinZeroMagnitudeStates outer, ContDiffAt ℝ 2 m (resolvedRayUnit q))
    (hkh : torus_ray_pos_homogeneous k)
    (hp : ∀ q ∈ graphJoinZeroMagnitudeStates outer, 0 < k (resolvedRayUnit q))
    (hδ : δ < 1) (hw : 1 ≤ w) (hc : 3 / 4 ≤ S.cStar)
    {orientation : ResolvedRayOrientation (graphJoinZeroMagnitudeStates outer)
      (resolvedRayVelocity k m Ω δ) w}
    (geometry : ResolvedRayWeightedGeometry orientation w) :
    let X n := (graphJoinMetricSignedPair (g (S.h (S.σ n)) (S.s (S.σ n)))
      (F (S.h (S.σ n))) δ (S.k (S.σ n)) (S.v (S.σ n))).1
    let Y n := (graphJoinSignedBracketPair (F (S.h (S.σ n))) δ
      (S.k (S.σ n)) (S.v (S.σ n))).2
    let phase n := graphJoinLargeRebasedPhase rate L₁ L₂ (S.s (S.σ n))
    let H n := carrierScale (S.k (S.σ n)) δ
    let N n t := max 1 (Real.log (1 / H n t))
    let χ := graphSourceCutoff houter (lt_add_one outer)
    let ρ := fun x ↦ 1 - graphSourceCutoff zero_lt_one one_lt_two x
    (∀ n, Measurable (X n) ∧ MemLp (X n) 2 ((volume : Measure ℝ).prod volume)) →
    (∀ n, Measurable (Y n) ∧ MemLp (Y n) 2 ((volume : Measure ℝ).prod volume)) →
    (∀ (s : Bool) (f : Ray → ℝ), ContDiff ℝ ∞ f →
      let σ := if s then w else -w
      let sheet n := fun x ↦ if s then highSignPlus (X n x) (Y n x) else highSignMinus (X n x) (Y n x)
      let G (r : Ray) := fderiv ℝ f r (resolvedRayVelocity k m Ω δ r σ) +
        ((2 * S.cStar + resolvedRayError k m Ω r) * σ) * f r
      ∃ (q : ℕ → WeylTestAmbient → ℝ) (M : ↥(Carrier outer) → ℝ)
        (ε : ℕ → ℝ) (r : ℕ → ℕ → ℝ),
        (∀ J, ContDiff ℝ ∞ (q J)) ∧
        Integrable M (if s then S.μPlus else S.μMinus) ∧
        (∀ J, ∀ᵐ x ∂(if s then S.μPlus else S.μMinus), ‖q J x.val‖ ≤ M x) ∧
        (∀ᵐ x ∂(if s then S.μPlus else S.μMinus),
          Tendsto (fun J ↦ q J x.val) atTop
            (𝓝 ((graphJoinZeroMagnitudeFace outer).indicator (fun y ↦ G (e y)) x))) ∧
        Tendsto ε atTop (𝓝 0) ∧
        (∀ J, Tendsto (r J) atTop (𝓝 0)) ∧
        (∀ J, ∀ᶠ n in atTop,
          |graphJoinEvaluatedRadianPairing Bcomp χ ρ (q J) (phase n) (H n) (N n) (sheet n)| ≤
            ε J + r J n)) →
    (∀ x ∈ graphJoinEndFaceSet outer φ, x.val.2.2.2.1 = 1 → x.val.2.2.2.2 ≠ 0 →
      ∃ D ∈ 𝓝[graphJoinFaceSet outer] x, Nonempty (GraphJoinRayTube outer S.μPlus S.μMinus D)) →
    S.μPlus = 0 ∧ S.μMinus = 0 := by
  intro X Y phase H N χ ρ hX hY hbal hscale
  exact S.sign_measures_eq_zero_of_band_exhaustion_and_zero_magnitude_transport
    hφ hφ₀ hband hfin S.zeroMagnitudeSheetMeasure_add hk hm hkh hp hδ hw hc geometry
    (fun s ↦ S.zeroMagnitudeSheetMeasure_weak_of_radian_balance hc_ell hell hB hk hm hp s
      hX hY (hbal s))
    hscale

end GraphJoinFailureSequence

end NLW
