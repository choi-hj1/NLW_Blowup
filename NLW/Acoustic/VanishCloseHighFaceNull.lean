module

public import NLW.Acoustic.VanishCloseHighFaceCarrier
import all NLW.Scalar.WeylPolynomialTests

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The position measure vanishes on the face `k = ∞`

Steps 2 and 3 of the proof of Proposition 8.1. The first excludes `l ≤ l₀ = 10⁻⁷`, where `l` is `k̂`
in the paper, by class (i) of Proposition 7.1 at unit magnitude for the image weighted by the band
cutoff. The second excludes `l ≥ l₀`, including `l = ∞`, by class (i) with threshold `M ≥ 10 / l₀ =
10⁸` and the null-line growth (7.5).

* `VanishCloseInfiniteFaceLaws.position_low_eq_zero`: step 2 of the proof of Proposition 8.1.
* `VanishCloseInfiniteFaceLaws.position_face_eq_zero`: the whole face.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace Topology NNReal ENNReal

namespace NLW

local notation "RayR" => ResolvedRayPhase Space
local notation "Rad" => highCompactRadius (E := Space)
local notation "Carrier" o => weylPolynomialTestSet (o + 1) (closedBall (0 : Space) 1)

namespace VanishCloseInfiniteFaceLaws

variable {outer δ c C₀ M : ℝ} {L : GraphJoinPlateauLimitSymbols (outer + 1)}
  {position : Measure (Carrier outer)} {current : Bool → Measure (Carrier outer)}

/-- Step 2 of the proof of Proposition 8.1: the position measure vanishes on `k = ∞`, `l ≤ 10⁻⁷`.
The current is at most `C₀` times the position measure on the face, and class (i) of Proposition 7.1
holds at unit magnitude over the ball of the tests. -/
theorem position_low_eq_zero (D : VanishCloseInfiniteFaceLaws L δ c position current)
    [IsFiniteMeasure position] [∀ s, IsFiniteMeasure (current s)] (hC₀ : 0 ≤ C₀)
    (hcδ : δ < 2 * c)
    (hdom : ∀ A, MeasurableSet A → A ⊆ graphJoinInfiniteFrequencyFace outer →
      |(current true).real A - (current false).real A| ≤ C₀ * position.real A)
    (hdir : ∀ᵐ x ∂position, ‖x.val.2.2.1‖ = 1) (hball : ∀ᵐ x ∂position, ‖x.val.2.1‖ ≤ outer)
    (hdir' : ∀ s, ∀ᵐ x ∂current s, ‖x.val.2.2.1‖ = 1)
    (hball' : ∀ s, ∀ᵐ x ∂current s, ‖x.val.2.1‖ ≤ outer)
    (hpaths : vanishCloseControlledBoxGeometry
      (L.mono (le_add_of_nonneg_right zero_le_one) : GraphJoinPlateauLimitSymbols outer) δ C₀ 1 1) :
    position ({x | vanishCloseStripCutoff D.strip x.val.2.2.2.2 = 1} ∩
      graphJoinInfiniteFrequencyFace outer) = 0 := by
  let φ := vanishCloseStripCutoff D.strip
  let G (μ : Measure (Carrier outer)) : Measure (Fin 11 → ℝ) := vanishCloseBandMeasure outer μ φ
  have hs : MeasurableSet (graphJoinInfiniteFrequencyFace outer) :=
    measurableSet_graphJoinInfiniteFrequencyFace
  have he : Measurable fun x : Carrier outer ↦ graphJoinRayCoordinates (fun _ ↦ 1) x.val :=
    (measurable_graphJoinRayCoordinates measurable_const).comp measurable_subtypeVal
  have hφ : Measurable fun x : Carrier outer ↦ φ x.val.2.2.2.2 :=
    (measurable_vanishCloseStripCutoff _).comp measurable_carrier_l
  have hφ₁ (x : Carrier outer) : φ x.val.2.2.2.2 ≤ 1 := vanishCloseStripCutoff_le_one _ _
  have hG (μ : Measure (Carrier outer)) [IsFiniteMeasure μ] : IsFiniteMeasure (G μ) :=
    isFiniteMeasure_logFaceRescaledMeasure _ _ hφ₁
  have := hG position
  have := hG (current true)
  have := hG (current false)
  have hbox {μ : Measure (Carrier outer)} (h₁ : ∀ᵐ x ∂μ, ‖x.val.2.2.1‖ = 1)
      (h₂ : ∀ᵐ x ∂μ, ‖x.val.2.1‖ ≤ outer) : ∀ᵐ x ∂G μ, x ∈ vanishCloseRayBox outer 1 1 :=
    vanishClose_ae_mem_rescaled hs he hφ (isCompact_vanishCloseRayBox _ _ _).isClosed
      ((h₁.and h₂).mono fun x hx _ _ ↦
        graphJoinRayCoordinates_mem_vanishCloseRayBox_of_norm_le hx.1 hx.2 ⟨le_rfl, le_rfl⟩)
  have hz : G position = 0 :=
    (L.mono (le_add_of_nonneg_right zero_le_one) :
      GraphJoinPlateauLimitSymbols outer).box_measure_eq_zero_of_signedLaw zero_lt_one hcδ hC₀
      (hbox hdir hball) (hbox (hdir' true) (hball' true)) (hbox (hdir' false) (hball' false))
      (fun B hB ↦ vanishCloseHigh_domination_rescaled hC₀ hs hdom he hφ₁ hB) D.band_law hpaths
  exact measure_inter_eq_zero_of_logFaceRescaledMeasure_eq_zero
    (measurableSet_eq_fun hφ measurable_const) he (fun _ hx ↦ hx) hz

/-- Steps 2 and 3 of the proof of Proposition 8.1: the position measure vanishes on the whole face
`k = ∞`. The path inputs are class (i) of Proposition 7.1 over the ball of the tests, at unit
magnitude with controls bounded by `C₀` and with threshold `M ≥ 10⁸` for controls bounded by one,
and the null-line growth (7.5) with some error `C`. -/
theorem position_face_eq_zero (D : VanishCloseInfiniteFaceLaws L δ c position current)
    [IsFiniteMeasure position] [∀ s, IsFiniteMeasure (current s)] (hC₀ : 0 ≤ C₀)
    (hM : 10 ^ 8 ≤ M) (hδ : 0 ≤ 1 + δ) (hc : 0 < 2 * c + 1) (hcδ : δ < 2 * c) (hΩ : L.Ω.1 ≠ 0)
    (hdom : ∀ A, MeasurableSet A → A ⊆ graphJoinInfiniteFrequencyFace outer →
      |(current true).real A - (current false).real A| ≤ C₀ * position.real A)
    (hdir : ∀ᵐ x ∂position, ‖x.val.2.2.1‖ = 1) (hball : ∀ᵐ x ∂position, ‖x.val.2.1‖ ≤ outer)
    (hdir' : ∀ s, ∀ᵐ x ∂current s, ‖x.val.2.2.1‖ = 1)
    (hball' : ∀ s, ∀ᵐ x ∂current s, ‖x.val.2.1‖ ≤ outer)
    (hpaths : vanishCloseControlledBoxGeometry
      (L.mono (le_add_of_nonneg_right zero_le_one) : GraphJoinPlateauLimitSymbols outer) δ C₀ 1 1)
    (hhigh : vanishCloseClassOneGeometry
      (L.mono (le_add_of_nonneg_right zero_le_one) : GraphJoinPlateauLimitSymbols outer) δ 1 M)
    {C : ℝ} (hlight : vanishCloseNullLineGrowth
      (L.mono (le_add_of_nonneg_right zero_le_one) : GraphJoinPlateauLimitSymbols outer) δ C) :
    position (graphJoinInfiniteFrequencyFace outer) = 0 := by
  have hs : MeasurableSet (graphJoinInfiniteFrequencyFace outer) :=
    measurableSet_graphJoinInfiniteFrequencyFace
  have hRad : Measurable Rad := (highCompactRadius (E := Space)).continuous.measurable
  let l₀ : ℝ := 1 / 10 ^ 7
  have hl₀ : 0 < l₀ := by norm_num [l₀]
  let Q (μ : Measure (Carrier outer)) : Measure RayR := vanishCloseHighMeasure outer D.strip μ
  have hQ (μ : Measure (Carrier outer)) [IsFiniteMeasure μ] : IsFiniteMeasure (Q μ) :=
    isFiniteMeasure_vanishCloseHighMeasure _ _
  have := hQ position
  have := hQ (current true)
  have := hQ (current false)
  have hΦ := measurable_vanishCloseHighPoint_carrier (outer := outer) D.strip
  have hlow := measure_eq_zero_iff_ae_notMem.mp
    (D.position_low_eq_zero hC₀ hcδ hdom hdir hball hdir' hball' hpaths)
  have hstates {μ : Measure (Carrier outer)} {r₀ : ℝ} (h₁ : ∀ᵐ x ∂μ, ‖x.val.2.2.1‖ = 1)
      (h₂ : ∀ᵐ x ∂μ, ‖x.val.2.1‖ ≤ outer)
      (h₃ : ∀ᵐ x ∂μ, x ∈ graphJoinInfiniteFrequencyFace outer →
        r₀ ≤ compactScaleMul x.val.2.2.2.2 D.strip) :
      ∀ᵐ x ∂Q μ, x ∈ vanishCloseHighStates outer r₀ := by
    refine (ae_map_iff hΦ.aemeasurable
      (isCompact_vanishCloseHighStates _ _).isClosed.measurableSet).mpr
        ((ae_restrict_iff' hs).mpr ?_)
    filter_upwards [h₁, h₂, h₃] with x hx₁ hx₂ hx₃ hx
    exact vanishCloseHighPoint_mem D.strip_pos hx₁ hx₂ (hx₃ hx)
  have hnn {μ : Measure (Carrier outer)} : ∀ᵐ x ∂μ, x ∈ graphJoinInfiniteFrequencyFace outer →
      0 ≤ compactScaleMul x.val.2.2.2.2 D.strip :=
    .of_forall fun x _ ↦ (vanishCloseHigh_scale_mem D.strip_pos (carrier_slot_mem x)).1
  have hz : Q position = 0 := by
    refine (L.mono (le_add_of_nonneg_right zero_le_one) :
      GraphJoinPlateauLimitSymbols outer).high_measure_eq_zero (c := c) (l₀ := l₀) (M := M) (C := C)
      (νP := Q (current true)) (νM := Q (current false)) hl₀ ?_ hδ hc (sub_pos.mpr hcδ) hΩ
      (hstates hdir hball ?_) (hstates (hdir' true) (hball' true) hnn)
      (hstates (hdir' false) (hball' false) hnn) ?_ ?_ D.high_law D.high_law_plus D.high_law_minus
      hhigh hlight
    · exact le_trans (by norm_num [l₀]) hM
    · filter_upwards [hlow] with x hx hxf
      by_contra hlt
      obtain ⟨h₁, h₂⟩ := vanishCloseHigh_le_of_scale_lt D.strip_pos hl₀ (carrier_slot_mem x)
        (lt_of_not_ge hlt)
      exact hx ⟨vanishCloseStripCutoff_eq_one h₁ h₂, hxf⟩
    · intro A hA hAs
      simp only [Q, vanishCloseHighMeasure_real _ hA]
      exact D.high_domination _ ((hΦ hA).inter hs) fun x hx ↦
        ⟨hx.2, vanishCloseHigh_pos_of_scale_pos (carrier_slot_mem x) (hAs hx.1)⟩
    · refine Measure.ext fun B hB ↦ ?_
      have hH : MeasurableSet {x | (10 : ℝ) / 11 < Rad x} := measurableSet_lt measurable_const hRad
      have hBH := hB.inter hH
      rw [Measure.restrict_apply hB, Measure.restrict_apply hB, add_apply]
      simp only [Q, vanishCloseHighMeasure_apply _ hBH]
      exact D.high_split _ ((hΦ hBH).inter hs) fun x hx ↦ ⟨hx.2, hx.1.2⟩
  have hz' : Q position univ = 0 := by rw [hz]; rfl
  simp only [Q] at hz'
  rwa [vanishCloseHighMeasure_apply _ MeasurableSet.univ, preimage_univ, univ_inter] at hz'

end VanishCloseInfiniteFaceLaws

end NLW
