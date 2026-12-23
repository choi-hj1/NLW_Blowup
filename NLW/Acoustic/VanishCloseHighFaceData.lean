module

public import NLW.Acoustic.VanishCloseHighFaceNull
public import NLW.Acoustic.VanishCloseLowCopyFace
import all NLW.Scalar.WeylPolynomialTests

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Face data with the identities of the paper on `k = ∞`

Propositions 8.6 and 8.1. These data differ from `GraphJoinPlateauLowCopyFaceData`, whose field
`band_law` is the collapsed identity with weight one on the whole face `k = ∞`. The paper has it
only with the weight `φ(l)`, which is `χ₀(k̂)` in (8.14) and vanishes for `l ≥ 2 · 10⁻⁷`; for larger
`l` (`k̂` in the paper) the magnitude is a variable of the identity (8.13), and for `l > 10` the two
signs have separate identities.

* `GraphJoinPlateauHighFaceData`: the data, with `VanishCloseInfiniteFaceLaws` on the face `k = ∞`,
  class (i) of Proposition 7.1 with the fixed-sign threshold `M`, and the growth (7.5).
* `GraphJoinPlateauHighFaceData.position_face_eq_zero`: the position measure vanishes on the face.
* `GraphJoinPlateauHighFaceData.nonempty_lowCopyFaceData`: hence the field `band_law` follows.
* `GraphJoinPlateauHighFace.toLowCopyFace`: the same for the predicate on sign measures.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace Topology NNReal ENNReal

namespace NLW

local notation "Ray" => (Fin 11 → ℝ)
local notation "RayR" => ResolvedRayPhase Space
local notation "Carrier" o => weylPolynomialTestSet (o + 1) (closedBall (0 : Space) 1)

section Data

/-- Corollary 7.2 and steps 1 and 2 of the proof of Proposition 8.1: face data for sign measures
`p`, `m` extracted with the comparison metric `Bcomp`, for the exponent `q`. The numerical constants
`M`, `C₀`, `Cβ` are parameters, not fields. All fields except `infinite`, `high_paths` and
`null_growth` are those of `GraphJoinPlateauLowCopyFaceData`. -/
structure GraphJoinPlateauHighFaceData (M C₀ Cβ : ℝ) (q : ℕ)
    (Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space) (outer δ c : ℝ)
    (p m : Measure (Carrier outer)) where
  symbols : GraphJoinPlateauLimitSymbols (outer + 1)
  rate_ne_zero : symbols.Ω.1 ≠ 0
  /-- The position measure `μ` of (8.13). -/
  position : Measure (Carrier outer)
  /-- The two parts of the current `ν` (`μ_𝖩` in (8.13)). -/
  current : Bool → Measure (Carrier outer)
  finite_position : IsFiniteMeasure position
  finite_current : ∀ s, IsFiniteMeasure (current s)
  position_ac : position ≪ (p + m).map (vanishCloseRescale symbols Bcomp)
  current_ac : ∀ s, current s ≪ (p + m).map (vanishCloseRescale symbols Bcomp)
  /-- The velocity measure is absolutely continuous with respect to the position measure. -/
  signs_ac : (p + m).map (vanishCloseRescale symbols Bcomp) ≪ position
  /-- The current is at most `C₀ μ` from the class (ii) threshold on, including `k = ∞`. -/
  domination : ∀ A : Set (Carrier outer), MeasurableSet A →
    (∀ x ∈ A, x ∈ graphJoinFiniteLogFace outer →
      classTwoThreshold ≤ 2 * Real.pi * graphJoinCompactMagnitude x.val) →
    |(current true).real A - (current false).real A| ≤ C₀ * position.real A
  /-- The identities on the face `k = ∞`: weighted by `φ(l)` for small `l` (8.14), (8.13) for `l >
  0`, and one for each sign for `l > 10` (Proposition 8.6). -/
  infinite : VanishCloseInfiniteFaceLaws symbols δ c position current
  /-- Centres of (2.20), divided by `2 π`. -/
  n : ℕ → ℝ
  /-- Widths of (2.20), divided by `2 π`. -/
  w : ℕ → ℝ
  width_pos : ∀ j, 0 < w j
  threshold_le : ∀ j, classTwoThreshold ≤ 2 * Real.pi * (n j - w j)
  monotone_center : Monotone n
  unbounded_center : ∀ t, ∃ j, t < n j
  window_ratio : ∀ j, n (j + 1) + w (j + 1) ≤ M * (n j - w j)
  gap : ∀ j, ∀ᵐ x ∂((p + m).map (vanishCloseRescale symbols Bcomp)),
    x ∈ graphJoinFiniteLogFace outer → 2 * w j ≤ |graphJoinCompactMagnitude x.val - n j|
  /-- The oscillator of the base family and its derivative. -/
  P : ℝ → ℝ
  g : ℝ → ℝ
  hasDerivAt_P : ∀ θ, HasDerivAt P (g θ) θ
  hasDerivAt_g : ∀ θ, HasDerivAt g (-(P θ ^ q)) θ
  pos_P : 0 < P 0
  even_P : Function.Even P
  antiperiodic_P : Function.Antiperiodic P Real.pi
  /-- (8.17) in the limit, with the fast angle. -/
  low : VanishCloseLowFast (symbols.mono (le_add_of_nonneg_right zero_le_one) :
      GraphJoinPlateauLimitSymbols outer) q
    (continuous_iff_continuousAt.mpr fun θ ↦ (hasDerivAt_P θ).continuousAt)
    (continuous_iff_continuousAt.mpr fun θ ↦ (hasDerivAt_g θ).continuousAt) δ c (n 0)
    (vanishCloseFiniteMeasure outer position fun _ ↦ 1)
  /-- (8.13) for all finite magnitudes. Below the threshold the current is the difference of the low
  copies. -/
  joined_law : ∀ f : Ray → ℝ, ContDiff ℝ ∞ f → (∃ d, ∀ x, d < x 10 → f x = 0) →
    (∫ x, vanishCloseTransport (symbols.field δ c) f x 0
        ∂vanishCloseFiniteMeasure outer position fun _ ↦ 1) +
      ((∫ x, (vanishCloseTransport (symbols.field δ c) f x 1 -
          vanishCloseTransport (symbols.field δ c) f x 0)
          ∂lowSignJoinCurrent (fun x : Ray ↦ 2 * Real.pi * x 10) (vanishCloseLowCopies low.η)
            (fun s ↦ vanishCloseFiniteMeasure outer (current s) fun _ ↦ 1) true) -
        (∫ x, (vanishCloseTransport (symbols.field δ c) f x 1 -
          vanishCloseTransport (symbols.field δ c) f x 0)
          ∂lowSignJoinCurrent (fun x : Ray ↦ 2 * Real.pi * x 10) (vanishCloseLowCopies low.η)
            (fun s ↦ vanishCloseFiniteMeasure outer (current s) fun _ ↦ 1) false)) = 0
  /-- Class (i) of Proposition 7.1 over the closed ball of the tests, for magnitude ratios at most
  `M` and arbitrary controls bounded by `C₀`. -/
  paths : ∀ lo hi, 0 < lo → lo ≤ hi → hi ≤ M * lo →
    vanishCloseControlledBoxGeometry (symbols.mono (le_add_of_nonneg_right zero_le_one) :
      GraphJoinPlateauLimitSymbols outer) δ C₀ lo hi
  /-- Class (i) of Proposition 7.1 with unbounded magnitude ratio: controls bounded by one which are
  a fixed sign on each interval with magnitude above `M`. -/
  high_paths : vanishCloseClassOneGeometry (symbols.mono (le_add_of_nonneg_right zero_le_one) :
    GraphJoinPlateauLimitSymbols outer) δ 1 M
  /-- (7.5): growth of the magnitude on arcs with a fixed sign. -/
  null_growth : ∃ C, vanishCloseNullLineGrowth
    (symbols.mono (le_add_of_nonneg_right zero_le_one) : GraphJoinPlateauLimitSymbols outer) δ C
  /-- States which contain the complete class (ii) paths. -/
  states : Set RayR
  states_subset : states ⊆ vanishCloseLowStates
    (symbols.mono (le_add_of_nonneg_right zero_le_one) : GraphJoinPlateauLimitSymbols outer)
      (2 * Real.pi * n 0)
  /-- Lemma 7.5 for class (ii). -/
  confined : vanishCloseLowConfined
    (symbols.mono (le_add_of_nonneg_right zero_le_one) : GraphJoinPlateauLimitSymbols outer)
      (2 * Real.pi * n 0) δ c C₀ (Real.sqrt (1 + 2 * oscillatorAlpha q))
      (4 * (Cβ * oscillatorAlpha q)) states
  /-- Class (ii) of Proposition 7.1 on these states. -/
  orientation : ResolvedRayOrientation states
    (resolvedRayVelocity symbols.k symbols.mom symbols.Ω δ) C₀
  geometry : ResolvedRayWeightedGeometry orientation (Real.sqrt (1 + 2 * oscillatorAlpha q))

variable {M C₀ Cβ outer δ c : ℝ} {q : ℕ} {Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space}
  {p m : Measure (Carrier outer)}

private theorem face_domination (D : GraphJoinPlateauHighFaceData M C₀ Cβ q Bcomp outer δ c p m)
    {A : Set (Carrier outer)} (hA : MeasurableSet A)
    (hAs : A ⊆ graphJoinInfiniteFrequencyFace outer) :
    |(D.current true).real A - (D.current false).real A| ≤ C₀ * D.position.real A :=
  D.domination A hA fun _ hx hxf ↦ absurd (hAs hx) hxf.2.ne

/-- Steps 2 and 3 of the proof of Proposition 8.1: the position measure of the data vanishes on the
whole face `k = ∞`. Assumed: `M ≥ 10⁸`, `C₀ ≥ 0`, `0 ≤ δ < 1`, `c ≥ 3 / 4`, and for the rescaled
sign measures, almost everywhere, unit directions and `‖y‖ ≤ outer`. -/
theorem GraphJoinPlateauHighFaceData.position_face_eq_zero
    (D : GraphJoinPlateauHighFaceData M C₀ Cβ q Bcomp outer δ c p m) (hM : 10 ^ 8 ≤ M)
    (hC₀ : 0 ≤ C₀) (hδ₀ : 0 ≤ δ) (hδ : δ < 1) (hc : 3 / 4 ≤ c)
    (hdir : ∀ᵐ x ∂((p + m).map (vanishCloseRescale D.symbols Bcomp)), ‖x.val.2.2.1‖ = 1)
    (hball : ∀ᵐ x ∂((p + m).map (vanishCloseRescale D.symbols Bcomp)), ‖x.val.2.1‖ ≤ outer) :
    D.position (graphJoinInfiniteFrequencyFace outer) = 0 := by
  have := D.finite_position
  have := D.finite_current
  obtain ⟨C, hC⟩ := D.null_growth
  exact D.infinite.position_face_eq_zero hC₀ hM (by linarith only [hδ₀]) (by linarith only [hc])
    (by linarith only [hδ, hc]) D.rate_ne_zero (fun A hA hAs ↦ face_domination D hA hAs)
    (D.position_ac.ae_le hdir) (D.position_ac.ae_le hball)
    (fun s ↦ (D.current_ac s).ae_le hdir) (fun s ↦ (D.current_ac s).ae_le hball)
    (D.paths 1 1 zero_lt_one le_rfl (by linarith only [hM])) D.high_paths hC

/-- Under the hypotheses of `position_face_eq_zero` the position measure vanishes on the face
`k = ∞`, hence the signed difference of the two parts of the current vanishes there: their
restrictions to the face agree. Neither restriction is shown to be zero. This gives the collapsed
identity with weight one, the field `band_law` of `GraphJoinPlateauLowCopyFaceData`. -/
theorem GraphJoinPlateauHighFaceData.nonempty_lowCopyFaceData
    (D : GraphJoinPlateauHighFaceData M C₀ Cβ q Bcomp outer δ c p m) (hM : 10 ^ 8 ≤ M)
    (hC₀ : 0 ≤ C₀) (hδ₀ : 0 ≤ δ) (hδ : δ < 1) (hc : 3 / 4 ≤ c)
    (hdir : ∀ᵐ x ∂((p + m).map (vanishCloseRescale D.symbols Bcomp)), ‖x.val.2.2.1‖ = 1)
    (hball : ∀ᵐ x ∂((p + m).map (vanishCloseRescale D.symbols Bcomp)), ‖x.val.2.1‖ ≤ outer) :
    Nonempty (GraphJoinPlateauLowCopyFaceData M C₀ Cβ q Bcomp outer δ c p m) := by
  have := D.finite_current
  have hz := D.position_face_eq_zero hM hC₀ hδ₀ hδ hc hdir hball
  have hs : MeasurableSet (graphJoinInfiniteFrequencyFace outer) :=
    measurableSet_graphJoinInfiniteFrequencyFace
  have hpos : D.position.restrict (graphJoinInfiniteFrequencyFace outer) = 0 :=
    Measure.restrict_eq_zero.mpr hz
  have hcur : (D.current true).restrict (graphJoinInfiniteFrequencyFace outer) =
      (D.current false).restrict (graphJoinInfiniteFrequencyFace outer) := by
    refine Measure.ext fun A hA ↦ ?_
    rw [Measure.restrict_apply hA, Measure.restrict_apply hA]
    have h := face_domination D (hA.inter hs) inter_subset_right
    have h₀ : D.position.real (A ∩ graphJoinInfiniteFrequencyFace outer) = 0 := by
      rw [measureReal_def, measure_mono_null inter_subset_right hz, ENNReal.toReal_zero]
    rw [h₀, mul_zero] at h
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
      (sub_eq_zero.mp (abs_nonpos_iff.mp h))
  exact ⟨{
    symbols := D.symbols
    rate_ne_zero := D.rate_ne_zero
    position := D.position
    current := D.current
    finite_position := D.finite_position
    finite_current := D.finite_current
    position_ac := D.position_ac
    current_ac := D.current_ac
    signs_ac := D.signs_ac
    domination := D.domination
    band_law := fun f _ ↦ by
      have h₁ : vanishCloseBandMeasure outer D.position (fun _ ↦ 1) = 0 := by
        unfold vanishCloseBandMeasure logFaceRescaledMeasure
        rw [hpos, withDensity_zero_left, Measure.map_zero]
      have h₂ : vanishCloseBandMeasure outer (D.current true) (fun _ ↦ 1) =
          vanishCloseBandMeasure outer (D.current false) fun _ ↦ 1 := by
        unfold vanishCloseBandMeasure logFaceRescaledMeasure
        rw [hcur]
      rw [h₁, h₂, integral_zero_measure, sub_self, add_zero]
    n := D.n
    w := D.w
    width_pos := D.width_pos
    threshold_le := D.threshold_le
    monotone_center := D.monotone_center
    unbounded_center := D.unbounded_center
    window_ratio := D.window_ratio
    gap := D.gap
    P := D.P
    g := D.g
    hasDerivAt_P := D.hasDerivAt_P
    hasDerivAt_g := D.hasDerivAt_g
    pos_P := D.pos_P
    even_P := D.even_P
    antiperiodic_P := D.antiperiodic_P
    low := D.low
    joined_law := D.joined_law
    paths := D.paths
    states := D.states
    states_subset := D.states_subset
    confined := D.confined
    orientation := D.orientation
    geometry := D.geometry }⟩

end Data

section Face

/-- The face data, required only for finite sign measures carried by the faces and by unit
directions over the closed ball of the tests. These properties of the extractions are proved. -/
@[expose] def GraphJoinPlateauHighFace (M C₀ Cβ : ℝ) (q : ℕ)
    (Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space) (o d c : ℝ)
    (p m : Measure (Carrier o)) : Prop :=
  IsFiniteMeasure p → IsFiniteMeasure m →
    (∀ᵐ x ∂(p + m), x.val.2.2.2.2 = 0 ∨ x.val.2.2.2.1 = 1) →
    (∀ᵐ x ∂(p + m), ‖x.val.2.2.1‖ = 1) → (∀ᵐ x ∂(p + m), ‖x.val.2.1‖ ≤ o) →
    Nonempty (GraphJoinPlateauHighFaceData M C₀ Cβ q Bcomp o d c p m)

/-- Proposition 8.1: the new face data imply the face data with the collapsed identity on the whole
face `k = ∞`. Assumed: `Bcomp` continuous, `M ≥ 10⁸`, `C₀ ≥ 0`, `0 ≤ δ < 1`, `c ≥ 3 / 4`. -/
theorem GraphJoinPlateauHighFace.toLowCopyFace {M C₀ Cβ outer δ c : ℝ} {q : ℕ}
    {Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space} {p m : Measure (Carrier outer)}
    (hB : Continuous Bcomp) (hM : 10 ^ 8 ≤ M) (hC₀ : 0 ≤ C₀) (hδ₀ : 0 ≤ δ) (hδ : δ < 1)
    (hc : 3 / 4 ≤ c) (h : GraphJoinPlateauHighFace M C₀ Cβ q Bcomp outer δ c p m) :
    GraphJoinPlateauLowCopyFace M C₀ Cβ q Bcomp outer δ c p m := by
  intro hp hm hfaces hdir hball
  obtain ⟨D⟩ := h hp hm hfaces hdir hball
  have hT := measurable_vanishCloseRescale D.symbols hB
  exact D.nonempty_lowCopyFaceData hM hC₀ hδ₀ hδ hc
    ((ae_map_iff hT.aemeasurable (measurableSet_eq_fun
      (continuous_snd.snd.fst.comp continuous_subtypeVal).norm.measurable measurable_const)).mpr
        hdir)
    ((ae_map_iff hT.aemeasurable (measurableSet_le
      (continuous_snd.fst.comp continuous_subtypeVal).norm.measurable measurable_const)).mpr hball)

end Face

end NLW
