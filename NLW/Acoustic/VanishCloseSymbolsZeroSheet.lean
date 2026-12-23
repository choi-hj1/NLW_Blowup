module

public import NLW.Acoustic.VanishCloseSymbolsLocal
public import NLW.Acoustic.PlateauZeroSheetLaw
import all NLW.Scalar.WeylPolynomialTests

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The zero-magnitude sheet and the low window of the limiting symbols

Lemma 8.11 and step 1 of the proof of Proposition 8.1, for limiting symbols as in
`VanishCloseSymbolsActual`.

* `GraphJoinPlateauLimitSymbols.contDiffAt_magnitude_unit` and its companions: regularity,
  homogeneity and positivity of the magnitude and momentum at unit directions over the ball of
  the symbols. These are the analytic hypotheses of the zero-sheet exclusion.
* `GraphJoinFailureSequence.zeroMagnitudeFace_eq_zero_of_symbols`: the zero-magnitude face is null
  for the large-shift signs, from the weak laws of the two actual sheets and the weighted
  class (ii) geometry over the closed ball of the tests only.
* `map_vanishCloseRescale_zeroMagnitudeFace`: the change of comparison metric does not affect the
  mass of the zero-magnitude face.
* `GraphJoinPlateauLocalFaceData.ofLowNull`: with the band cutoff equal to one, a null low window
  supplies every ray tube of the local face data.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace Topology NNReal ENNReal

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Carrier" o => weylPolynomialTestSet (o + 1) (closedBall (0 : Space) 1)
local notation "RayR" => ResolvedRayPhase Space

section Symbols

/-- The resolved states of zero magnitude over the closed ball of radius `R`. -/
@[expose] def vanishCloseZeroStates (R : ℝ) : Set RayR :=
  torusPhaseSet ×ˢ (closedBall (0 : Space) R ×ˢ (({0} : Set ℝ) ×ˢ sphere (0 : Space) 1))

theorem isCompact_vanishCloseZeroStates (R : ℝ) : IsCompact (vanishCloseZeroStates R) :=
  isCompact_torusPhaseSet.prod
    ((isCompact_closedBall _ _).prod (isCompact_singleton.prod (isCompact_sphere _ _)))

variable {R : ℝ} (L : GraphJoinPlateauLimitSymbols R)

/-- The metric is positive at the unit direction of a zero state. -/
theorem GraphJoinPlateauLimitSymbols.metric_pos_zeroStates {q : RayR}
    (hq : q ∈ vanishCloseZeroStates R) :
    0 < ⟪L.b (L.p₀, q.1, q.2.1) q.2.2.2, q.2.2.2⟫_ℝ :=
  L.metric_pos _ hq.1 _ hq.2.1 _ hq.2.2.2

theorem GraphJoinPlateauLimitSymbols.contDiffAt_magnitude_unit {q : RayR}
    (hq : q ∈ vanishCloseZeroStates R) : ContDiffAt ℝ 2 L.k (resolvedRayUnit q) :=
  contDiffAt_graph_hamiltonianK
    (L.smooth_metric.comp (contDiff_const.prodMk contDiff_id)).contDiffAt
    (L.metric_pos_zeroStates hq)

theorem GraphJoinPlateauLimitSymbols.contDiff_momentum : ContDiff ℝ 2 L.mom :=
  contDiff_graph_hamiltonianM (L.smooth_drift.comp (contDiff_const.prodMk contDiff_id))

theorem GraphJoinPlateauLimitSymbols.magnitude_unit_pos {q : RayR}
    (hq : q ∈ vanishCloseZeroStates R) : 0 < L.k (resolvedRayUnit q) :=
  graph_hamiltonianK_pos (L.metric_pos_zeroStates hq)

/-- Class (ii) of Corollary 7.2 at `k = 0`: a finite measure on the zero states over the closed
ball, stationary for a fixed control copy of the limiting symbols, vanishes when the weighted class
(ii) geometry holds over that ball. All conditions on the magnitude and the momentum are proved for
the symbols. -/
theorem GraphJoinPlateauLimitSymbols.zero_states_measure_eq_zero
    {μ : Measure RayR} [IsFiniteMeasure μ] {δ c w σ : ℝ}
    (hμ : ∀ᵐ q ∂μ, q ∈ vanishCloseZeroStates R)
    (hδ : δ < 1) (hw : 1 ≤ w) (hc : 3 / 4 ≤ c) (hσ : σ = w ∨ σ = -w)
    {orientation : ResolvedRayOrientation (vanishCloseZeroStates R)
      (resolvedRayVelocity L.k L.mom L.Ω δ) w}
    (geometry : ResolvedRayWeightedGeometry orientation w)
    (hweak : ∀ f : RayR → ℝ, ContDiff ℝ ∞ f →
      (∫ q, fderiv ℝ f q (resolvedRayVelocity L.k L.mom L.Ω δ q σ) +
        ((2 * c + resolvedRayError L.k L.mom L.Ω q) * σ) * f q ∂μ) = 0) :
    μ = 0 := by
  have hrad (q : RayR) (hq : q ∈ vanishCloseZeroStates R) : q.2.2.1 = 0 :=
    mem_singleton_iff.mp hq.2.2.1
  exact measure_eq_zero_of_resolved_zero_magnitude_stationarity
    (isCompact_vanishCloseZeroStates R)
    (fun q hq ↦ ⟨hq.1, (hrad q hq).ge, mem_sphere_zero_iff_norm.mp hq.2.2.2⟩) hrad hμ
    (fun q hq ↦ L.contDiffAt_magnitude_unit hq) (fun _ _ ↦ L.contDiff_momentum.contDiffAt)
    (graph_hamiltonianK_pos_homogeneous _) (fun q hq ↦ L.magnitude_unit_pos hq)
    hδ hw hc hσ geometry hweak

end Symbols

section LargeShift

variable {δ h₀ c₀ c₁ a outer : ℝ} {ho : 0 < outer} {rate : Angles} {L₁ L₂ : ℝ}
  {Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space}
  {F : ℝ → AdjointProfiles 3 (2 * Real.pi)} {g : ℝ → ℝ → ℝ → Fin 3 → Fin 3 → Space → ℝ}
  (S : GraphJoinFailureSequence δ h₀ c₀ c₁ a outer ho rate L₁ L₂ Bcomp F g)

/-- The two actual zero sheets are carried by the states over the closed ball of the tests. The
support hypothesis is `GraphJoinFailureSequence.ae_norm_le_of_metric_bounds`. -/
theorem GraphJoinFailureSequence.ae_mem_vanishCloseZeroStates
    (hball : ∀ᵐ x ∂(S.μPlus + S.μMinus), ‖x.val.2.1‖ ≤ outer) (s : Bool) :
    ∀ᵐ q ∂S.zeroMagnitudeSheetMeasure s, q ∈ vanishCloseZeroStates outer := by
  have he : Measurable fun x : Carrier outer ↦ graphJoinCarrierChart x.val :=
    graphJoinCarrierChart.continuous.measurable.comp measurable_subtypeVal
  have hb : ∀ᵐ x ∂(if s then S.μPlus else S.μMinus), ‖x.val.2.1‖ ≤ outer := by
    cases s
    · exact (ae_add_measure_iff.mp hball).2
    · exact (ae_add_measure_iff.mp hball).1
  have hq : ∀ᵐ q ∂S.zeroMagnitudeSheetMeasure s, ‖q.2.1‖ ≤ outer := by
    refine (ae_map_iff he.aemeasurable
      (measurableSet_le continuous_snd.fst.norm.measurable measurable_const)).mpr ?_
    exact ae_restrict_of_ae hb
  filter_upwards [S.ae_mem_zeroMagnitudeSheetMeasure s, hq] with q hq₁ hq₂
  exact ⟨hq₁.1, mem_closedBall_zero_iff.mpr hq₂, hq₁.2.2.1, hq₁.2.2.2⟩

/-- Class (ii) of Corollary 7.2 at `k = 0`: the zero-magnitude face is null for the large-shift
signs. The remaining hypotheses are the weak laws of the two actual sheets for the limiting symbols
and the weighted class (ii) geometry over the closed ball. -/
theorem GraphJoinFailureSequence.zeroMagnitudeFace_eq_zero_of_symbols
    (hball : ∀ᵐ x ∂(S.μPlus + S.μMinus), ‖x.val.2.1‖ ≤ outer)
    (L : GraphJoinPlateauLimitSymbols outer) {w : ℝ}
    (hδ : δ < 1) (hw : 1 ≤ w) (hc : 3 / 4 ≤ S.cStar)
    {orientation : ResolvedRayOrientation (vanishCloseZeroStates outer)
      (resolvedRayVelocity L.k L.mom L.Ω δ) w}
    (geometry : ResolvedRayWeightedGeometry orientation w)
    (hweak : ∀ (s : Bool) (f : RayR → ℝ), ContDiff ℝ ∞ f →
      let σ := if s then w else -w
      (∫ q, fderiv ℝ f q (resolvedRayVelocity L.k L.mom L.Ω δ q σ) +
        ((2 * S.cStar + resolvedRayError L.k L.mom L.Ω q) * σ) * f q
          ∂S.zeroMagnitudeSheetMeasure s) = 0) :
    (S.μPlus + S.μMinus) (graphJoinZeroMagnitudeFace outer) = 0 := by
  have hzero (s : Bool) : S.zeroMagnitudeSheetMeasure s = 0 := by
    have := S.isFiniteMeasure_zeroMagnitudeSheetMeasure s
    refine L.zero_states_measure_eq_zero (S.ae_mem_vanishCloseZeroStates hball s) hδ hw hc ?_
      geometry (hweak s)
    cases s
    · exact Or.inr rfl
    · exact Or.inl rfl
  have he : Measurable fun x : Carrier outer ↦ graphJoinCarrierChart x.val :=
    graphJoinCarrierChart.continuous.measurable.comp measurable_subtypeVal
  apply Measure.restrict_eq_zero.mp
  apply (Measure.map_eq_zero_iff he.aemeasurable).mp
  rw [← S.zeroMagnitudeSheetMeasure_add, hzero true, hzero false, add_zero]

end LargeShift

section Rescale

variable {outer : ℝ}

private theorem zeroSheet_scaleMul_eq_zero_iff {s r : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hr : 0 < r) :
    compactScaleMul s r = 0 ↔ s = 0 := by
  have hd := (compactScaleMul_pos_denominator hs hr).ne'
  rw [compactScaleMul, div_eq_zero_iff, or_iff_left hd, mul_eq_zero, or_iff_left hr.ne']

/-- The change of the comparison metric preserves the mass of the zero-magnitude face, so the
zero-sheet exclusion is independent of the comparison metric used in the extraction. -/
theorem map_vanishCloseRescale_zeroMagnitudeFace (L : GraphJoinPlateauLimitSymbols (outer + 1))
    {Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space} (hB : Continuous Bcomp)
    (μ : Measure (Carrier outer)) :
    μ.map (vanishCloseRescale L Bcomp) (graphJoinZeroMagnitudeFace outer) =
      μ (graphJoinZeroMagnitudeFace outer) := by
  rw [Measure.map_apply (measurable_vanishCloseRescale L hB)
    (measurableSet_graphJoinZeroMagnitudeFace outer)]
  congr 1
  ext x
  have h : x.val ∈ weylPhaseTorus ×ˢ (closedBall (0 : Space) (outer + 1) ×ˢ
    (closedBall (0 : Space) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))) := x.property
  have hf := vanishCloseFactor_pos L Bcomp x.val
  exact and_congr (zeroSheet_scaleMul_eq_zero_iff h.2.2.2.2 hf)
    (zeroSheet_scaleMul_eq_zero_iff h.2.2.2.1 hf)

end Rescale

section Low

variable {outer δ c : ℝ} {p m : Measure (Carrier outer)}

/-- The finite face at magnitude below `n₀`, including zero magnitude. -/
@[expose] def vanishCloseLowFace (outer n₀ : ℝ) : Set (Carrier outer) :=
  {x | x.val.2.2.2.2 = 0 ∧ x.val.2.2.2.1 < 1 ∧ graphJoinCompactMagnitude x.val < n₀}

/-- If the low face is null for signs carried by the faces, every point of it has a null
neighborhood, which carries ray-tube data. -/
theorem exists_rayTube_of_lowFace_null {n₀ : ℝ} (hn₀ : 0 < n₀)
    (hfaces : ∀ᵐ x ∂(p + m), x.val.2.2.2.2 = 0 ∨ x.val.2.2.2.1 = 1)
    (hlow : (p + m) (vanishCloseLowFace outer n₀) = 0) {x : Carrier outer}
    (hx : x ∈ vanishCloseLowFace outer n₀) (s : Set (Carrier outer)) :
    ∃ D ∈ 𝓝[s] x, Nonempty (GraphJoinRayTube outer p m D) := by
  have hiff {y : Carrier outer} (hy : y.val.2.2.2.1 < 1) :
      graphJoinCompactMagnitude y.val < n₀ ↔ y.val.2.2.2.1 < n₀ / (1 + n₀) := by
    change y.val.2.2.2.1 / (1 - y.val.2.2.2.1) < n₀ ↔ _
    rw [div_lt_iff₀ (sub_pos.mpr hy), lt_div_iff₀ (by positivity)]
    constructor <;> intro h <;> linarith only [h]
  have hlt : n₀ / (1 + n₀) < 1 := (div_lt_one (by positivity)).mpr (by linarith only)
  let U : Set (Carrier outer) := {y | y.val.2.2.2.1 < n₀ / (1 + n₀)}
  have hU : IsOpen U :=
    isOpen_lt (continuous_snd.snd.snd.fst.comp continuous_subtypeVal) continuous_const
  have hnull : (p + m) U = 0 := by
    have h₁ : ∀ᵐ y ∂(p + m), y ∉ vanishCloseLowFace outer n₀ :=
      measure_eq_zero_iff_ae_notMem.mp hlow
    refine measure_eq_zero_iff_ae_notMem.mpr ?_
    filter_upwards [hfaces, h₁] with y hy hy₁ hyU
    have hy1 : y.val.2.2.2.1 < 1 := lt_trans hyU hlt
    exact hy₁ ⟨hy.resolve_right hy1.ne, hy1, (hiff hy1).mpr hyU⟩
  rw [add_apply, add_eq_zero] at hnull
  exact ⟨U, mem_nhdsWithin_of_mem_nhds (hU.mem_nhds ((hiff hx.2.1).mp hx.2.2)),
    nonempty_graphJoinRayTube_of_null hnull.1 hnull.2⟩

/-- Steps 1 and 2 of the proof of Proposition 8.1: local face data without ray tubes. The band
cutoff is one, so the band face is covered by its slice law, and the null low face supplies the
tubes below the first window. -/
@[expose] def GraphJoinPlateauLocalFaceData.ofLowNull
    (L : GraphJoinPlateauLimitSymbols (outer + 1))
    (band_law : vanishCloseSignedLaw (L.field δ c)
      (vanishCloseBandMeasure outer (p + m) fun _ ↦ 1)
      (vanishCloseBandMeasure outer p fun _ ↦ 1) (vanishCloseBandMeasure outer m fun _ ↦ 1))
    {M : ℝ} (hM : 1 ≤ M) {n w : ℕ → ℝ} (hw : ∀ j, 0 < w j) (hwn : ∀ j, w j < n j)
    (hn : Monotone n) (hn' : ∀ t, ∃ j, t < n j)
    (hratio : ∀ j, n (j + 1) + w (j + 1) ≤ M * (n j - w j))
    (gap : ∀ j, ∀ᵐ x ∂(p + m), x ∈ graphJoinFiniteLogFace outer →
      2 * w j ≤ |graphJoinCompactMagnitude x.val - n j|)
    (finite_law : vanishCloseWindowSignedLaw (L.field δ c)
      (vanishCloseFiniteMeasure outer (p + m) fun _ ↦ 1)
      (vanishCloseFiniteMeasure outer p fun _ ↦ 1) (vanishCloseFiniteMeasure outer m fun _ ↦ 1))
    (paths : ∀ lo hi, 0 < lo → lo ≤ hi → hi ≤ M * lo →
      vanishCloseBoxGeometry (L.mono (le_add_of_nonneg_right zero_le_one) :
        GraphJoinPlateauLimitSymbols outer) δ lo hi)
    (hfaces : ∀ᵐ x ∂(p + m), x.val.2.2.2.2 = 0 ∨ x.val.2.2.2.1 = 1)
    (hlow : (p + m) (vanishCloseLowFace outer (n 0)) = 0) :
    GraphJoinPlateauLocalFaceData outer δ c p m where
  symbols := L
  φ := fun _ ↦ 1
  measurable_band := measurable_const
  band_le_one := fun _ ↦ le_rfl
  band_law := band_law
  M := M
  one_le_threshold := hM
  n := n
  w := w
  width_pos := hw
  width_lt_center := hwn
  monotone_center := hn
  unbounded_center := hn'
  window_ratio := hratio
  gap := gap
  finite_law := finite_law
  paths := paths
  tubes := fun x hx _ hcase ↦ by
    have hu : x.val.2.2.2.1 ≠ 1 := fun h ↦ hx.2 (Or.inl ⟨rfl, h⟩)
    have hmem : x.val ∈ weylPhaseTorus ×ˢ (closedBall (0 : Space) (outer + 1) ×ˢ
      (closedBall (0 : Space) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))) := x.property
    have hl := hcase.resolve_left fun h ↦ h.2 rfl
    exact exists_rayTube_of_lowFace_null ((hw 0).trans (hwn 0)) hfaces hlow
      ⟨hl.1, lt_of_le_of_ne hmem.2.2.2.1.2 hu, hl.2⟩ _

/-- The low face is null when the zero-magnitude face and the low part of the open face are. -/
theorem lowFace_eq_zero_of_zero_of_open {μ : Measure (Carrier outer)} {n₀ : ℝ}
    (h₀ : μ (graphJoinZeroMagnitudeFace outer) = 0)
    (h₁ : μ {x | x.val.2.2.2.2 = 0 ∧ x.val.2.2.2.1 ∈ Ioo (0 : ℝ) 1 ∧
      graphJoinCompactMagnitude x.val < n₀} = 0) :
    μ (vanishCloseLowFace outer n₀) = 0 := by
  refine measure_mono_null (fun x hx ↦ ?_) (measure_union_null h₀ h₁)
  have hmem : x.val ∈ weylPhaseTorus ×ˢ (closedBall (0 : Space) (outer + 1) ×ˢ
    (closedBall (0 : Space) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))) := x.property
  rcases hmem.2.2.2.1.1.eq_or_lt with h | h
  · exact Or.inl ⟨hx.1, h.symm⟩
  · exact Or.inr ⟨hx.1, ⟨h, hx.2.1⟩, hx.2.2⟩

end Low

end NLW
