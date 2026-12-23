module

public import NLW.Acoustic.VanishCloseSignGaps
public import NLW.Acoustic.GraphJoinCurrentReadout

/-! # Support and integrability of transported tests for the readouts

Section 8.9, (8.14), and step 1 of the proof of Proposition 8.1.

For a smooth test with magnitude support in a compact window, the transport of
the actual joined-graph ray field vanishes off the window, and on the window
the unit-direction carrier points land in a compact box where the field is
continuous (metric positivity of the limiting symbols). No global continuity of
the actual field is used (it fails, `VanishCloseFieldDiscontinuity`).

* `vanishCloseTransport_eq_zero_of_window`: the transport of a windowed test
  vanishes off the window.
* `vanishClose_ae_window_mem_box`: carrier points of unit direction with
  magnitude in the window have ray coordinates in the box.
* `GraphJoinPlateauLimitSymbols.integrable_transport_window`,
  `GraphJoinPlateauLimitSymbols.integrable_transport_box`: integrability of the
  transports.
* `GraphJoinFailureSequence.vanishCloseBandSignedExpr_eq_readouts`: a change of
  coordinates used by the band signed laws downstream. It proves no vanishing.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace Topology NNReal ENNReal

namespace NLW

local notation "Ray" => (Fin 11 → ℝ)
local notation "Carrier" o => weylPolynomialTestSet (o + 1) (closedBall (0 : Space) 1)

/-- The transport of a test supported in a magnitude window vanishes off the
window. -/
theorem vanishCloseTransport_eq_zero_of_window (A : Ray → ℝ →ᵃ[ℝ] (Ray × ℝ)) {f : Ray → ℝ}
    {a d : ℝ} (hf₀ : ∀ x, x 10 ∉ Icc a d → f x = 0) {x : Ray} (hx : x 10 ∉ Icc a d)
    (w : ℝ) : vanishCloseTransport A f x w = 0 := by
  have hopen : IsOpen {y : Ray | y 10 ∉ Icc a d} :=
    (isClosed_Icc.preimage (continuous_apply 10)).isOpen_compl
  have hev : f =ᶠ[𝓝 x] fun _ ↦ 0 := Filter.mem_of_superset (hopen.mem_nhds hx) fun y hy ↦ hf₀ y hy
  rw [vanishCloseTransport, hev.fderiv_eq, hf₀ x hx]
  simp

/-- Unit-direction carrier points of the finite face with magnitude in a window
have ray coordinates in the corresponding box. -/
theorem vanishClose_ae_window_mem_box {outer : ℝ} {μ : Measure (Carrier outer)}
    (hdir : ∀ᵐ x ∂μ, ‖x.val.2.2.1‖ = 1) (a d : ℝ) :
    ∀ᵐ y ∂vanishCloseFiniteMeasure outer μ (fun _ ↦ 1),
      y 10 ∈ Icc a d → y ∈ vanishCloseRayBox (outer + 1) a d := by
  have hg : Measurable fun x : Carrier outer ↦
      graphJoinRayCoordinates graphJoinCompactMagnitude x.val :=
    (measurable_graphJoinRayCoordinates measurable_graphJoinCompactMagnitude).comp
      measurable_subtypeVal
  have hP : MeasurableSet {y : Ray | y 10 ∈ Icc a d → y ∈ vanishCloseRayBox (outer + 1) a d} :=
    (measurableSet_Icc.preimage (measurable_pi_apply 10)).compl.union
      (isCompact_vanishCloseRayBox _ _ _).isClosed.measurableSet |>.congr (by
        ext y
        simp only [mem_union, mem_compl_iff, mem_preimage, mem_ofPred_eq]
        tauto)
  refine (ae_map_iff hg.aemeasurable hP).mpr ?_
  rw [ae_withDensity_iff (by fun_prop),
    ae_restrict_iff' measurableSet_graphJoinFiniteLogFace]
  exact hdir.mono fun x hx _ _ hk ↦ graphJoinRayCoordinates_mem_vanishCloseRayBox hx hk

/-- The transport of the actual field applied to a windowed test is integrable
for a finite measure whose window points lie in the box. -/
theorem GraphJoinPlateauLimitSymbols.integrable_transport_window {R : ℝ}
    (L : GraphJoinPlateauLimitSymbols R) {δ c a d : ℝ} {ν : Measure Ray} [IsFiniteMeasure ν]
    (hν : ∀ᵐ x ∂ν, x 10 ∈ Icc a d → x ∈ vanishCloseRayBox R a d)
    {f : Ray → ℝ} (hf : ContDiff ℝ ∞ f) (hf₀ : ∀ x, x 10 ∉ Icc a d → f x = 0) (w : ℝ) :
    Integrable (fun x ↦ vanishCloseTransport (L.field δ c) f x w) ν := by
  have hK := isCompact_vanishCloseRayBox R a d
  have hcont : ContinuousOn (fun x ↦ vanishCloseTransport (L.field δ c) f x w)
      (vanishCloseRayBox R a d) := fun x hx ↦ by
    have hA := continuousAt_logFaceRayField_graphJoin L.p₀ L.Ω δ c w L.smooth_metric
      L.smooth_drift (L.metric_pos_box hx)
    exact ((((hf.continuous_fderiv (by simp)).continuousAt.clm_apply hA.fst)).add
      (hA.snd.mul hf.continuous.continuousAt)).continuousWithinAt
  have hint : Integrable ((vanishCloseRayBox R a d).indicator
      fun x ↦ vanishCloseTransport (L.field δ c) f x w) ν :=
    (integrable_indicator_iff hK.isClosed.measurableSet).mpr (hcont.integrableOn_compact hK)
  refine hint.congr (hν.mono fun x hx ↦ ?_)
  by_cases hm : x 10 ∈ Icc a d
  · exact indicator_of_mem (hx hm) _
  · rw [indicator_of_notMem (fun h ↦ hm (vanishCloseRayBox_magnitude h))]
    rw [show (fun x ↦ vanishCloseTransport (L.field δ c) f x w) x =
      vanishCloseTransport (L.field δ c) f x w from rfl,
      vanishCloseTransport_eq_zero_of_window _ hf₀ hm w]

/-- The transport of the actual field is integrable for a finite measure carried
by a box. -/
theorem GraphJoinPlateauLimitSymbols.integrable_transport_box {R : ℝ}
    (L : GraphJoinPlateauLimitSymbols R) {δ c lo hi : ℝ} {ν : Measure Ray} [IsFiniteMeasure ν]
    (hν : ∀ᵐ x ∂ν, x ∈ vanishCloseRayBox R lo hi) {f : Ray → ℝ} (hf : ContDiff ℝ ∞ f)
    (w : ℝ) : Integrable (fun x ↦ vanishCloseTransport (L.field δ c) f x w) ν := by
  have hK := isCompact_vanishCloseRayBox R lo hi
  have hcont : ContinuousOn (fun x ↦ vanishCloseTransport (L.field δ c) f x w)
      (vanishCloseRayBox R lo hi) := fun x hx ↦ by
    have hA := continuousAt_logFaceRayField_graphJoin L.p₀ L.Ω δ c w L.smooth_metric
      L.smooth_drift (L.metric_pos_box hx)
    exact ((((hf.continuous_fderiv (by simp)).continuousAt.clm_apply hA.fst)).add
      (hA.snd.mul hf.continuous.continuousAt)).continuousWithinAt
  have hint : Integrable ((vanishCloseRayBox R lo hi).indicator
      fun x ↦ vanishCloseTransport (L.field δ c) f x w) ν :=
    (integrable_indicator_iff hK.isClosed.measurableSet).mpr (hcont.integrableOn_compact hK)
  exact hint.congr (hν.mono fun x hx ↦ indicator_of_mem hx _)

/-- Helper for the band signed laws ((8.34)): on the large-shift extraction the signed expression of
the actual field on the band section, with a multiplier `φ ≤ 1`, equals the polarized readout of the
four limits. This is a change of coordinates only: neither side is shown to vanish.
-/
theorem GraphJoinFailureSequence.vanishCloseBandSignedExpr_eq_readouts
    {δ h₀ c₀ c₁ a outer : ℝ} {ho : 0 < outer} {rate : ℝ × ℝ} {L₁ L₂ : ℝ}
    {Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space}
    {F : ℝ → AdjointProfiles 3 (2 * Real.pi)}
    {g : ℝ → ℝ → ℝ → Fin 3 → Fin 3 → Space → ℝ}
    (S : GraphJoinFailureSequence δ h₀ c₀ c₁ a outer ho rate L₁ L₂ Bcomp F g)
    (L : GraphJoinPlateauLimitSymbols (outer + 1)) {δ' c' : ℝ} {φ : ℝ → ℝ≥0}
    (hφ : Measurable φ) (hφ₁ : ∀ t, φ t ≤ 1) {f : Ray → ℝ} (hf : ContDiff ℝ ∞ f) :
    (∫ x, vanishCloseTransport (L.field δ' c') f x 0
        ∂vanishCloseBandMeasure outer (S.μPlus + S.μMinus) φ) +
      ((∫ x, (vanishCloseTransport (L.field δ' c') f x 1 -
            vanishCloseTransport (L.field δ' c') f x 0)
          ∂vanishCloseBandMeasure outer S.μPlus φ) -
        (∫ x, (vanishCloseTransport (L.field δ' c') f x 1 -
            vanishCloseTransport (L.field δ' c') f x 0)
          ∂vanishCloseBandMeasure outer S.μMinus φ)) =
      (∑ j, ∫ x, Matrix.trace (graphJoinCurrentReadoutMatrix
          (vanishCloseTransport (L.field δ' c') f x 0)
          (vanishCloseTransport (L.field δ' c') f x 1 - vanishCloseTransport (L.field δ' c') f x 0) *
          weylPolarizationMatrix (Pi.single j 1))
        ∂vanishCloseBandMeasure outer (S.μ j) φ).re := by
  have := S.isFiniteMeasure_plus
  have := S.isFiniteMeasure_minus
  have : IsFiniteMeasure (vanishCloseBandMeasure outer (S.μPlus + S.μMinus) φ) :=
    isFiniteMeasure_logFaceRescaledMeasure _ _ (fun _ ↦ hφ₁ _)
  have he : Measurable fun x : Carrier outer ↦ graphJoinRayCoordinates (fun _ ↦ 1) x.val :=
    (measurable_graphJoinRayCoordinates measurable_const).comp measurable_subtypeVal
  have hbox : ∀ᵐ x ∂vanishCloseBandMeasure outer (S.μPlus + S.μMinus) φ,
      x ∈ vanishCloseRayBox (outer + 1) 1 1 :=
    vanishClose_ae_mem_rescaled measurableSet_graphJoinInfiniteFrequencyFace he
      (hφ.comp measurable_carrier_l) (isCompact_vanishCloseRayBox _ _ _).isClosed
      (S.vanishClose_ae_unit_direction.mono fun _ hx _ _ ↦
        graphJoinRayCoordinates_mem_vanishCloseRayBox hx ⟨le_rfl, le_rfl⟩)
  have hi (w : ℝ) := L.integrable_transport_box (δ := δ') (c := c') hbox hf w
  exact (S.rescaled_trace_eq_signed_readouts (graphJoinInfiniteFrequencyFace outer) he
    (fun x ↦ φ x.val.2.2.2.2) (hi 0) ((hi 1).sub (hi 0))).symm

end NLW
