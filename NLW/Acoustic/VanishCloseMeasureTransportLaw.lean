module

public import NLW.Acoustic.VanishCloseMeasureTransportFace
public import NLW.Acoustic.VanishCloseMeasureTransportIdentity
public import NLW.Acoustic.VanishCloseAssembleFaceBasic

import all NLW.Acoustic.VanishCloseGapExtractionFace
import all NLW.Scalar.WeylPolynomialTests
import NLW.Acoustic.VanishCloseLawReadouts
import NLW.Acoustic.VanishCloseReadoutWindow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The transport law of the limit measures

(8.13). The limits of the pairings of the displacement and the velocity and the finite-scale
balances give the transport law at positive magnitudes, with the weights `ρ ^ 2` for the position
measure and `ρ` for the current.

* `integral_vanishCloseFiniteMeasure_rescale`: integrals over the rescaled finite face.
* `exists_measureTransport_law`: the transport law.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff ENNReal InnerProductSpace NNReal Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "CT" => ScalarCoordinates 3
local notation "PS" => ℝ × WeylPhaseAmbient × Space
local notation "WS" => WeylPhaseAmbient × Space
local notation "Ray" => (Fin 11 → ℝ)
local notation "Carrier" o => weylPolynomialTestSet (o + 1) (closedBall (0 : Space) 1)

variable {outer : ℝ} (L : GraphJoinPlateauLimitSymbols (outer + 1))
  {B : WeylPhaseAmbient × Space → Space →L[ℝ] Space}

/-- The finite face in the rescaled coordinates is the finite face with the frozen magnitude. -/
theorem vanishCloseFiniteMeasure_rescale (hB : Continuous B) (μ : Measure (Carrier outer)) :
    vanishCloseFiniteMeasure outer (μ.map (vanishCloseRescale L B)) (fun _ ↦ 1) =
      Measure.map (fun x : Carrier outer ↦ graphJoinRayCoordinates (vanishCloseFrozenMagnitude L B) x.val)
        (μ.restrict (graphJoinFiniteLogFace outer)) := by
  have hT : Measurable (vanishCloseRescale L B) := measurable_vanishCloseRescale L hB
  have he : Measurable fun x : Carrier outer ↦ graphJoinRayCoordinates graphJoinCompactMagnitude x.val :=
    (measurable_graphJoinRayCoordinates measurable_graphJoinCompactMagnitude).comp measurable_subtypeVal
  have hface : vanishCloseRescale L B ⁻¹' graphJoinFiniteLogFace outer = graphJoinFiniteLogFace outer :=
    Set.ext fun x ↦ vanishCloseGapRescale_mem_finiteLogFace
      (f := fun x : Carrier outer ↦ vanishCloseFactor L B x.val) (fun x ↦ vanishCloseFactor_pos L B x.val) x
  unfold vanishCloseFiniteMeasure logFaceRescaledMeasure
  have h₁ : ((μ.map (vanishCloseRescale L B)).restrict (graphJoinFiniteLogFace outer)).withDensity
      (fun _ ↦ ((1 : ℝ≥0) : ℝ≥0∞)) =
        (μ.map (vanishCloseRescale L B)).restrict (graphJoinFiniteLogFace outer) := by
    rw [ENNReal.coe_one]
    exact withDensity_one
  rw [h₁, Measure.restrict_map hT measurableSet_graphJoinFiniteLogFace, hface, Measure.map_map he hT]
  refine Measure.map_congr ((ae_restrict_mem measurableSet_graphJoinFiniteLogFace).mono fun x hx ↦ ?_)
  have h := graphJoinCompactMagnitude_vanishCloseRescale L B hx.2
  change graphJoinRayCoordinates graphJoinCompactMagnitude (vanishCloseRescale L B x).val =
    graphJoinRayCoordinates (vanishCloseFrozenMagnitude L B) x.val
  unfold graphJoinRayCoordinates
  rw [h]
  rfl

/-- Integrals over the rescaled finite face of a weighted measure. -/
theorem integral_vanishCloseFiniteMeasure_rescale (hB : Continuous B) (ν : Measure (Carrier outer))
    (w : C(Carrier outer, ℝ)) (hw : ∀ x, 0 ≤ w x) {g : Ray → ℝ}
    (hg : AEStronglyMeasurable g (vanishCloseFiniteMeasure outer
      ((assembleFaceWeighted ν w).map (vanishCloseRescale L B)) fun _ ↦ 1)) :
    ∫ y, g y ∂vanishCloseFiniteMeasure outer ((assembleFaceWeighted ν w).map (vanishCloseRescale L B))
        (fun _ ↦ 1) = ∫ x in graphJoinFiniteLogFace outer,
      w x * g (graphJoinRayCoordinates (vanishCloseFrozenMagnitude L B) x.val) ∂ν := by
  have hr : Measurable fun x : Carrier outer ↦ graphJoinRayCoordinates (vanishCloseFrozenMagnitude L B) x.val :=
    (measurable_graphJoinRayCoordinates (measurable_vanishCloseFrozenMagnitude L hB)).comp measurable_subtypeVal
  have hm : Measurable fun x : Carrier outer ↦ (w x).toNNReal := w.continuous.measurable.real_toNNReal
  rw [vanishCloseFiniteMeasure_rescale L hB] at hg ⊢
  rw [integral_map hr.aemeasurable hg]
  have hd : (assembleFaceWeighted ν w).restrict (graphJoinFiniteLogFace outer) =
      (ν.restrict (graphJoinFiniteLogFace outer)).withDensity fun x ↦ ((w x).toNNReal : ℝ≥0∞) :=
    restrict_withDensity measurableSet_graphJoinFiniteLogFace _
  rw [hd, integral_withDensity_eq_integral_smul hm]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  change (w x).toNNReal • g _ = _
  rw [NNReal.smul_def, Real.coe_toNNReal _ (hw x), smul_eq_mul]

/-- (8.13): for the limiting symbols, with eight derivatives and flat exterior, and for a positive
magnitude `b` there is a lower bound `β` of the covectors such that, for every sequence whose
pairings have limits above `β` and satisfy the finite-scale balances, the transport law holds above
`b`, with the weight `ρ ^ 2` of the position measure and the weight `ρ` of the current. The measures
are finite and carried by unit directions and by the closed ball of the sources. -/
theorem exists_measureTransport_law (ho : 0 < outer) {κ : ℝ} (hκ : 0 < κ) (hB : Continuous B)
    (hell : ∀ p ∈ weylPhaseTorus, ∀ y x, κ * ‖x‖ ^ 2 ≤ inner ℝ x (B (p, y) x)) {r r' : ℝ}
    (hL : VanishCloseMeasureTransportSymbols L r) (hr : r + 1 ≤ r') {b : ℝ} (hb : 0 < b) :
    ∃ β > (0 : ℝ), ∀ {δ c : ℝ} {H : ℕ → ℝ → ℝ} {θ : ℕ → ℝ → WeylPhaseAmbient} {v : ℕ → CT → ℂ}
      {D : ℕ → Fin 3 → CT → ℝ} {ν₀ νP νM : Measure (Carrier outer)},
      IsFiniteMeasure ν₀ → IsFiniteMeasure νP → IsFiniteMeasure νM →
      (∀ᵐ x ∂ν₀, ‖x.val.2.2.1‖ = 1 ∧ ‖x.val.2.1‖ ≤ outer) →
      (∀ᵐ x ∂νP, ‖x.val.2.2.1‖ = 1 ∧ ‖x.val.2.1‖ ≤ outer) →
      (∀ᵐ x ∂νM, ‖x.val.2.2.1‖ = 1 ∧ ‖x.val.2.1‖ ≤ outer) →
      VanishCloseMeasureTransportLimits ho B β H θ (fun n ↦ assembleDisplacement (H n) (v n))
        (fun n ↦ scalarSpatialFourier (scalarTransport (D n) (v n))) ν₀ νP νM →
      VanishCloseAssembleBalances L r' δ c H θ v D →
      vanishCloseWindowSignedLawAbove b (L.field δ c)
        (vanishCloseFiniteMeasure outer ((assembleFacePosition L ν₀).map (vanishCloseRescale L B)) fun _ ↦ 1)
        (vanishCloseFiniteMeasure outer
          ((assembleFaceWeighted νP (vanishCloseGapMetricRatio L)).map (vanishCloseRescale L B)) fun _ ↦ 1)
        (vanishCloseFiniteMeasure outer
          ((assembleFaceWeighted νM (vanishCloseGapMetricRatio L)).map (vanishCloseRescale L B)) fun _ ↦ 1) := by
  obtain ⟨κ₁, hκ₁, M, hM, χ, hχ, hχc, hχe, hχ₁⟩ := exists_measureTransport_cutoff ho L
  have hellχ : measureTransportElliptic L κ₁ M χ := fun z hz ↦ (hχe z hz).2
  refine ⟨b / (2 * √M), by positivity, ?_⟩
  intro δ c H θ v D ν₀ νP νM hf₀ hfP hfM hs₀ hsP hsM hlim hbal a d hba f hf hfw
  have ha : 0 < a := hb.trans_le hba
  let G := measureTransportTest L χ f
  -- the test and its region
  have hG : ContDiff ℝ 1 G := contDiff_measureTransportTest ha hfw hχ hf
  have hGc : HasCompactSupport G := hasCompactSupport_measureTransportTest ha hfw hκ₁ hM hχc hellχ
  have hGr : tsupport G ⊆ measureTransportRegion ho (b / (2 * √M)) := fun x hx ↦ by
    refine ⟨?_, (hχe _ (tsupport_measureTransportTest hfw hx).1).1⟩
    refine lt_of_lt_of_le ?_ (measureTransportTest_covector ha hfw hκ₁ hM hellχ hx).1
    have hs : 0 < √M := Real.sqrt_pos.mpr hM
    rw [div_lt_div_iff₀ (by positivity) hs]
    have h := mul_pos ha hs
    have h' := mul_le_mul_of_nonneg_right hba hs.le
    linarith only [h, h']
  have hid := measureTransport_identity hL hr (by positivity) hB hlim hbal hG hGc hGr
  -- the weights and the transport form
  let ρ : C(Carrier outer, ℝ) := ⟨vanishCloseGapMetricRatio L, continuous_vanishCloseGapMetricRatio L⟩
  have hρ (x : Carrier outer) : 0 ≤ ρ x := (vanishCloseGapMetricRatio_pos L x).le
  let T (x : Ray) (w : ℝ) : ℝ := vanishCloseTransport (L.field δ c) f x w
  let e (x : Carrier outer) : Ray := graphJoinRayCoordinates (vanishCloseFrozenMagnitude L B) x.val
  have hmeas (ν : Measure (Carrier outer)) [IsFiniteMeasure ν] (w : C(Carrier outer, ℝ))
      (hs : ∀ᵐ x ∂ν, ‖x.val.2.2.1‖ = 1 ∧ ‖x.val.2.1‖ ≤ outer) (t : ℝ) :
      AEStronglyMeasurable (fun x ↦ T x t) (vanishCloseFiniteMeasure outer
        ((assembleFaceWeighted ν w).map (vanishCloseRescale L B)) fun _ ↦ 1) := by
    have := isFiniteMeasure_assembleFaceWeighted ν w
    have : IsFiniteMeasure ((assembleFaceWeighted ν w).map (vanishCloseRescale L B)) :=
      Measure.isFiniteMeasure_map _ _
    have : IsFiniteMeasure (vanishCloseFiniteMeasure outer
        ((assembleFaceWeighted ν w).map (vanishCloseRescale L B)) fun _ ↦ 1) :=
      isFiniteMeasure_logFaceRescaledMeasure _ _ fun _ ↦ le_rfl
    have hdir : ∀ᵐ x ∂((assembleFaceWeighted ν w).map (vanishCloseRescale L B)), ‖x.val.2.2.1‖ = 1 := by
      refine (ae_map_iff (measurable_vanishCloseRescale L hB).aemeasurable (measurableSet_eq_fun
        (continuous_snd.snd.fst.comp continuous_subtypeVal).norm.measurable measurable_const)).mpr ?_
      exact (assembleFaceWeighted_ac ν w).ae_le (hs.mono fun x hx ↦ hx.1)
    exact (L.integrable_transport_window (GraphJoinFailureSequence.vanishClose_ae_window_mem_box_slot
      measurable_graphJoinCompactMagnitude hdir a d) hf hfw t).aestronglyMeasurable
  -- the values of the two symbols
  have hdens {ν : Measure (Carrier outer)} (hs : ∀ᵐ x ∂ν, ‖x.val.2.2.1‖ = 1 ∧ ‖x.val.2.1‖ ≤ outer) :
      measureTransportIntegral B 1 (measureTransportFirst L δ c G) ν =
          -(∫ x in graphJoinFiniteLogFace outer, ρ x * (T (e x) 1 - T (e x) 0) ∂ν) / (2 * Real.pi) ∧
        measureTransportIntegral B 2 (measureTransportSecond L G) ν =
          (∫ x in graphJoinFiniteLogFace outer, ρ x ^ 2 * T (e x) 0 ∂ν) / (2 * Real.pi) ^ 2 := by
    have hp : ∀ᵐ x ∂ν.restrict (graphJoinFiniteLogFace outer),
        x ∈ graphJoinFiniteLogFace outer ∧ ‖x.val.2.2.1‖ = 1 ∧ ‖x.val.2.1‖ ≤ outer :=
      (ae_restrict_mem measurableSet_graphJoinFiniteLogFace).and (ae_restrict_of_ae hs)
    unfold measureTransportIntegral
    rw [← integral_neg, ← integral_div, ← integral_div]
    exact ⟨integral_congr_ae (hp.mono fun x hx ↦ (measureTransport_density_eq hκ hell hL hχ hχ₁ ha hf hfw δ c x
        hx.2.1 hx.2.2 hx.1).1),
      integral_congr_ae (hp.mono fun x hx ↦ (measureTransport_density_eq hκ hell hL hχ hχ₁ ha hf hfw δ c x
        hx.2.1 hx.2.2 hx.1).2)⟩
  have i₀ := integral_vanishCloseFiniteMeasure_rescale L hB ν₀ (ρ ^ 2) (fun x ↦ sq_nonneg _)
    (hmeas ν₀ (ρ ^ 2) hs₀ 0)
  have iP := integral_vanishCloseFiniteMeasure_rescale L hB νP ρ hρ
    ((hmeas νP ρ hsP 1).sub (hmeas νP ρ hsP 0))
  have iM := integral_vanishCloseFiniteMeasure_rescale L hB νM ρ hρ
    ((hmeas νM ρ hsM 1).sub (hmeas νM ρ hsM 0))
  unfold measureTransportDefect at hid
  rw [(hdens hsP).1, (hdens hsM).1, (hdens hs₀).2] at hid
  refine (congrArg₂ (· + ·) i₀ (congrArg₂ (· - ·) iP iM)).trans ?_
  change (∫ x in graphJoinFiniteLogFace outer, ρ x ^ 2 * T (e x) 0 ∂ν₀) +
    ((∫ x in graphJoinFiniteLogFace outer, ρ x * (T (e x) 1 - T (e x) 0) ∂νP) -
      ∫ x in graphJoinFiniteLogFace outer, ρ x * (T (e x) 1 - T (e x) 0) ∂νM) = 0
  have hπ := Real.two_pi_pos
  have key (A P Q : ℝ) (h : -(-P / (2 * Real.pi) - -Q / (2 * Real.pi)) +
      2 * Real.pi * (A / (2 * Real.pi) ^ 2) = 0) : A + (P - Q) = 0 := by
    field_simp at h
    linarith only [h]
  exact key _ _ _ hid

end NLW
