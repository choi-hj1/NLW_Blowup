module

public import NLW.Acoustic.VanishCloseSymbolsCompare
public import NLW.Acoustic.VanishCloseSymbolsSupport
public import NLW.Acoustic.VanishCloseSignNullTubes
import all NLW.Scalar.WeylPolynomialTests

import Mathlib.Tactic.Linarith

/-! # Face data over the closed ball of the tests

Proposition 7.1 and step 1 of the proof of Proposition 8.1. The path geometry of the paper concerns
the rays of the physical graph over the support of the tests. The carrier of the extraction is
larger: between the radii `outer` and `outer + 1` the coefficients are interpolated to the identity,
and no path estimate is proved in that layer. By `VanishCloseSymbolsSupport` the limit measures give
no mass to it. This module therefore asks for box geometry only over the closed ball of radius
`outer`, and for ray tubes only at points over that ball.

* `GraphJoinPlateauLimitSymbols.mono`: restriction of the limiting symbols to a smaller ball.
* `GraphJoinPlateauLocalFaceData`: gap-window face data over the closed ball.
* `graph_join_plateau_basic_false_of_local_face`: with these data, basic normalized tests are
  impossible. No limit-measure endpoint is stated here: a use has to keep the parameter order
  (threshold `M` numerical and fixed before `ε`, rounded odd exponent `p`, then `δ`).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace Topology NNReal ENNReal

namespace NLW

local notation "CT" => ScalarCoordinates 3
local notation "Angles" => ℝ × ℝ
local notation "Slow" => Angles × Space
local notation "Wave" => (Angles × ℝ) × Space
local notation "Carrier" o => weylPolynomialTestSet (o + 1) (closedBall (0 : Space) 1)
local notation "ST" => ℝ × Space
local notation "MST" => (Measure.prod (volume : Measure ℝ) (volume : Measure Space))

section Faces

/-- The limiting symbols over a smaller ball. -/
@[expose] def GraphJoinPlateauLimitSymbols.mono {R R' : ℝ} (h : R' ≤ R)
    (L : GraphJoinPlateauLimitSymbols R) : GraphJoinPlateauLimitSymbols R' where
  b := L.b
  B := L.B
  p₀ := L.p₀
  Ω := L.Ω
  smooth_metric := L.smooth_metric
  smooth_drift := L.smooth_drift
  metric_pos := fun θ hθ y hy ↦ L.metric_pos θ hθ y (closedBall_subset_closedBall h hy)

/-- A unit-direction carrier point over the closed ball of radius `outer` has ray coordinates in
the box of that radius. -/
theorem graphJoinRayCoordinates_mem_vanishCloseRayBox_of_norm_le {outer lo hi : ℝ}
    {κ : WeylTestAmbient → ℝ} {x : Carrier outer} (hu : ‖x.val.2.2.1‖ = 1)
    (hy : ‖x.val.2.1‖ ≤ outer) (hκ : κ x.val ∈ Icc lo hi) :
    graphJoinRayCoordinates κ x.val ∈ vanishCloseRayBox outer lo hi := by
  rw [mem_vanishCloseRayBox, logFaceRayToResolved_graphJoinRayCoordinates, hu, inv_one,
    one_smul]
  exact ⟨vanishClose_chartPhase_mem x, mem_closedBall_zero_iff.mpr hy, hκ,
    mem_sphere_zero_iff_norm.mpr hu⟩

/-- Step 1 of the proof of Proposition 8.1 and Corollary 7.2: gap-window face data in which the
class (i) path geometry and the ray tubes are required only over the closed ball of radius `outer`.
The weak laws, bands and windows are as in `GraphJoinPlateauSignGapFaceData`. -/
structure GraphJoinPlateauLocalFaceData (outer δ c : ℝ) (p m : Measure (Carrier outer)) where
  symbols : GraphJoinPlateauLimitSymbols (outer + 1)
  φ : ℝ → ℝ≥0
  measurable_band : Measurable φ
  band_le_one : ∀ t, φ t ≤ 1
  band_law : vanishCloseSignedLaw (symbols.field δ c) (vanishCloseBandMeasure outer (p + m) φ)
    (vanishCloseBandMeasure outer p φ) (vanishCloseBandMeasure outer m φ)
  /-- The class (i) threshold of Proposition 7.1. -/
  M : ℝ
  one_le_threshold : 1 ≤ M
  /-- Centers of the instability bands. -/
  n : ℕ → ℝ
  /-- Widths of the instability bands. -/
  w : ℕ → ℝ
  width_pos : ∀ j, 0 < w j
  width_lt_center : ∀ j, w j < n j
  monotone_center : Monotone n
  unbounded_center : ∀ t, ∃ j, t < n j
  window_ratio : ∀ j, n (j + 1) + w (j + 1) ≤ M * (n j - w j)
  gap : ∀ j, ∀ᵐ x ∂(p + m), x ∈ graphJoinFiniteLogFace outer →
    2 * w j ≤ |graphJoinCompactMagnitude x.val - n j|
  finite_law : vanishCloseWindowSignedLaw (symbols.field δ c)
    (vanishCloseFiniteMeasure outer (p + m) fun _ ↦ 1)
    (vanishCloseFiniteMeasure outer p fun _ ↦ 1) (vanishCloseFiniteMeasure outer m fun _ ↦ 1)
  /-- Class (i) of Proposition 7.1, only over the closed ball of radius `outer`. -/
  paths : ∀ lo hi, 0 < lo → lo ≤ hi → hi ≤ M * lo →
    vanishCloseBoxGeometry (symbols.mono (le_add_of_nonneg_right zero_le_one) :
      GraphJoinPlateauLimitSymbols outer) δ lo hi
  tubes : ∀ x ∈ graphJoinFaceSet outer \ graphJoinLogExcludedSet outer φ (vanishCloseGapWindow n w),
    ‖x.val.2.1‖ ≤ outer →
    (x.val.2.2.2.1 = 1 ∧ φ x.val.2.2.2.2 ≠ 1) ∨
      (x.val.2.2.2.2 = 0 ∧ graphJoinCompactMagnitude x.val < n 0) →
    ∃ D ∈ 𝓝[graphJoinFaceSet outer \ graphJoinLogExcludedSet outer φ (vanishCloseGapWindow n w)] x,
      Nonempty (GraphJoinRayTube outer p m D)

/-- The signed law of the actual field on the `j`-th gap window. -/
theorem GraphJoinPlateauLocalFaceData.window_law {outer δ c : ℝ}
    {p m : Measure (Carrier outer)} (D : GraphJoinPlateauLocalFaceData outer δ c p m) (j : ℕ) :
    vanishCloseSignedLaw (D.symbols.field δ c)
      (vanishCloseFiniteMeasure outer (p + m) (vanishCloseGapWindow D.n D.w j))
      (vanishCloseFiniteMeasure outer p (vanishCloseGapWindow D.n D.w j))
      (vanishCloseFiniteMeasure outer m (vanishCloseGapWindow D.n D.w j)) := by
  have hχ := (continuous_vanishCloseGapCutoff D.n D.w j).measurable
  have e (μ : Measure (Carrier outer)) :
      vanishCloseFiniteMeasure outer μ (vanishCloseGapWindow D.n D.w j) =
        (vanishCloseFiniteMeasure outer μ fun _ ↦ 1).withDensity
          fun y ↦ (vanishCloseGapCutoff D.n D.w j (y 10) : ℝ≥0∞) :=
    vanishCloseFiniteMeasure_comp_eq_withDensity μ hχ
  have hd {μ : Measure (Carrier outer)}
      (h₀ : ∀ᵐ x ∂μ, x ∈ graphJoinFiniteLogFace outer →
        2 * D.w j ≤ |graphJoinCompactMagnitude x.val - D.n j|)
      (h₁ : ∀ᵐ x ∂μ, x ∈ graphJoinFiniteLogFace outer →
        2 * D.w (j + 1) ≤ |graphJoinCompactMagnitude x.val - D.n (j + 1)|) :
      ∀ᵐ y ∂vanishCloseFiniteMeasure outer μ (fun _ ↦ 1),
        deriv (fun t ↦ (vanishCloseGapCutoff D.n D.w j t : ℝ)) (y 10) = 0 :=
    ((vanishClose_ae_gap_finiteMeasure h₀).and (vanishClose_ae_gap_finiteMeasure h₁)).mono
      fun _ hy ↦ deriv_vanishCloseGapCutoff_eq_zero D.width_pos hy.1 hy.2
  rw [e, e, e]
  exact vanishCloseSignedLaw_withDensity_of_window (contDiff_vanishCloseGapCutoff D.n D.w j)
    (sub_pos.mpr (D.width_lt_center j))
    (fun t ht ↦ by_contra fun h ↦ ht (mem_Icc_of_vanishCloseGapCutoff_ne_zero D.width_pos h))
    (hd (D.gap j) (D.gap (j + 1)))
    (hd (ae_add_measure_iff.mp (D.gap j)).1 (ae_add_measure_iff.mp (D.gap (j + 1))).1)
    (hd (ae_add_measure_iff.mp (D.gap j)).2 (ae_add_measure_iff.mp (D.gap (j + 1))).2)
    D.finite_law

/-- Local face data for finite sign measures carried by unit directions over the closed ball give
the actual face data of `VanishCloseActualField`. -/
theorem GraphJoinPlateauLocalFaceData.nonempty_actual {outer δ c : ℝ}
    {p m : Measure (Carrier outer)} [IsFiniteMeasure p] [IsFiniteMeasure m]
    (hdir : ∀ᵐ x ∂(p + m), ‖x.val.2.2.1‖ = 1) (hball : ∀ᵐ x ∂(p + m), ‖x.val.2.1‖ ≤ outer)
    (D : GraphJoinPlateauLocalFaceData outer δ c p m) :
    Nonempty (GraphJoinPlateauActualFaceData outer δ c p m) := by
  let L : GraphJoinPlateauLimitSymbols outer :=
    D.symbols.mono (le_add_of_nonneg_right zero_le_one)
  have hband := L.nonempty_actualSliceLaw zero_lt_one (lo := 1) (hi := 1)
    measurableSet_graphJoinInfiniteFrequencyFace
    ((measurable_graphJoinRayCoordinates measurable_const).comp measurable_subtypeVal)
    (D.measurable_band.comp measurable_carrier_l) (fun x ↦ D.band_le_one _)
    ((hdir.and hball).mono fun x hx _ _ ↦
      graphJoinRayCoordinates_mem_vanishCloseRayBox_of_norm_le hx.1 hx.2 ⟨le_rfl, le_rfl⟩)
    D.band_law
    ((D.paths 1 1 zero_lt_one le_rfl (by linarith only [D.one_le_threshold])).toPathLaw
      c zero_lt_one)
  have hfin (j : ℕ) : Nonempty (GraphJoinPlateauActualSliceLaw
      (vanishCloseFiniteMeasure outer (p + m) (vanishCloseGapWindow D.n D.w j)) δ c) := by
    have ha : 0 < D.n j - D.w j := sub_pos.mpr (D.width_lt_center j)
    have had : D.n j - D.w j ≤ D.n (j + 1) + D.w (j + 1) := by
      linarith only [D.monotone_center (Nat.le_succ j), D.width_pos j, D.width_pos (j + 1)]
    exact L.nonempty_actualSliceLaw ha measurableSet_graphJoinFiniteLogFace
      ((measurable_graphJoinRayCoordinates measurable_graphJoinCompactMagnitude).comp
        measurable_subtypeVal)
      ((measurable_vanishCloseGapWindow D.n D.w j).comp measurable_carrier_u)
      (fun x ↦ vanishCloseGapWindow_le_one _ _ _ _)
      ((hdir.and hball).mono fun x hx _ hψ ↦
        graphJoinRayCoordinates_mem_vanishCloseRayBox_of_norm_le hx.1 hx.2
          (mem_Icc_of_vanishCloseGapCutoff_ne_zero D.width_pos hψ))
      (D.window_law j) ((D.paths _ _ ha had (D.window_ratio j)).toPathLaw c ha)
  obtain ⟨Lb⟩ := hband
  -- the open set of points outside the closed ball is null for both sign measures
  let U : Set (Carrier outer) := {x | outer < ‖x.val.2.1‖}
  have hU : IsOpen U :=
    isOpen_lt continuous_const (continuous_snd.fst.comp continuous_subtypeVal).norm
  have hU₀ {μ : Measure (Carrier outer)} (h : ∀ᵐ x ∂μ, ‖x.val.2.1‖ ≤ outer) : μ U = 0 := by
    rw [ae_iff] at h
    simpa only [not_le] using h
  exact ⟨{ φ := D.φ
           ψ := vanishCloseGapWindow D.n D.w
           measurable_band := D.measurable_band
           measurable_finite := measurable_vanishCloseGapWindow D.n D.w
           band_le_one := D.band_le_one
           finite_le_one := vanishCloseGapWindow_le_one D.n D.w
           band := Lb
           finite := fun j ↦ Classical.choice (hfin j)
           tubes := fun x hx ↦ by
             rcases le_or_gt ‖x.val.2.1‖ outer with hy | hy
             · exact D.tubes x hx hy
                 (vanishClose_lowOrBand_of_mem_faceSet_diff D.width_pos D.unbounded_center hx)
             · exact ⟨U, mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hy),
                 nonempty_graphJoinRayTube_of_null (hU₀ (ae_add_measure_iff.mp hball).1)
                   (hU₀ (ae_add_measure_iff.mp hball).2)⟩ }⟩

/-- Local face data for the sign measures rescaled to the frozen metric of the same limiting
symbols; required only for measures carried by unit directions over the closed ball. -/
@[expose] def GraphJoinPlateauLocalFace
    (Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space) (o d c : ℝ)
    (p m : Measure (Carrier o)) : Prop :=
  IsFiniteMeasure p → IsFiniteMeasure m → (∀ᵐ x ∂(p + m), ‖x.val.2.2.1‖ = 1) →
    (∀ᵐ x ∂(p + m), ‖x.val.2.1‖ ≤ o) →
    ∃ (L : GraphJoinPlateauLimitSymbols (o + 1))
      (D : GraphJoinPlateauLocalFaceData o d c (p.map (vanishCloseRescale L Bcomp))
        (m.map (vanishCloseRescale L Bcomp))), D.symbols = L

/-- Local face data exclude finite sign measures carried by the faces and by unit directions over
the closed ball. -/
theorem GraphJoinPlateauLocalFace.sign_measures_eq_zero
    {Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space} (hB : Continuous Bcomp)
    {outer δ c : ℝ} {p m : Measure (Carrier outer)} [hp : IsFiniteMeasure p]
    [hm : IsFiniteMeasure m] (hc : 0 < 2 * c - δ)
    (hfaces : ∀ᵐ x ∂(p + m), x.val.2.2.2.2 = 0 ∨ x.val.2.2.2.1 = 1)
    (hdir : ∀ᵐ x ∂(p + m), ‖x.val.2.2.1‖ = 1) (hball : ∀ᵐ x ∂(p + m), ‖x.val.2.1‖ ≤ outer)
    (hF : GraphJoinPlateauLocalFace Bcomp outer δ c p m) : p = 0 ∧ m = 0 := by
  obtain ⟨L, D, -⟩ := hF hp hm hdir hball
  have hT := measurable_vanishCloseRescale L hB
  have hadd : p.map (vanishCloseRescale L Bcomp) + m.map (vanishCloseRescale L Bcomp) =
      (p + m).map (vanishCloseRescale L Bcomp) := (Measure.map_add _ _ hT).symm
  have hdir' : ∀ᵐ x ∂(p.map (vanishCloseRescale L Bcomp) + m.map (vanishCloseRescale L Bcomp)),
      ‖x.val.2.2.1‖ = 1 := by
    rw [hadd]
    refine (ae_map_iff hT.aemeasurable (measurableSet_eq_fun ?_ measurable_const)).mpr hdir
    exact (continuous_snd.snd.fst.comp continuous_subtypeVal).norm.measurable
  have hball' : ∀ᵐ x ∂(p.map (vanishCloseRescale L Bcomp) + m.map (vanishCloseRescale L Bcomp)),
      ‖x.val.2.1‖ ≤ outer := by
    rw [hadd]
    refine (ae_map_iff hT.aemeasurable (measurableSet_le ?_ measurable_const)).mpr hball
    exact (continuous_snd.fst.comp continuous_subtypeVal).norm.measurable
  have hfaces' : ∀ᵐ x ∂(p.map (vanishCloseRescale L Bcomp) + m.map (vanishCloseRescale L Bcomp)),
      x.val.2.2.2.2 = 0 ∨ x.val.2.2.2.1 = 1 := by
    rw [hadd]
    refine (ae_map_iff hT.aemeasurable ?_).mpr
      (hfaces.mono fun x hx ↦ vanishCloseRescale_faces L Bcomp hx)
    exact (measurableSet_eq_fun measurable_carrier_l measurable_const).union
      (measurableSet_eq_fun measurable_carrier_u measurable_const)
  obtain ⟨A⟩ := D.nonempty_actual hdir' hball'
  obtain ⟨U⟩ := A.nonempty_uniform
  obtain ⟨h₁, h₂⟩ := U.sign_measures_eq_zero hc hfaces'
  exact ⟨(Measure.map_eq_zero_iff hT.aemeasurable).mp h₁,
    (Measure.map_eq_zero_iff hT.aemeasurable).mp h₂⟩

/-- Step 1 of the proof of Theorem 5: basic normalized tests are impossible when every signed
extraction carries local face data. The faces, the unit directions and the spatial support of the
extraction are proved, not assumed. -/
theorem graph_join_plateau_basic_false_of_local_face
    {outer δ c : ℝ} (ho : 0 < outer) (hδ : 0 ≤ δ) (hc : 0 < 2 * c - δ)
    {h : ℕ → ℝ} (hh : ∀ n, h n ∈ Ioc (0 : ℝ) 1) (hh₀ : Tendsto h atTop (𝓝 0))
    {v : ℕ → CT → ℂ} (hv : ∀ n, IsAdjointTest (graphJoinTestBall outer) (v n))
    (hb : ∀ n, adjointBracketNorm (v n) = 1)
    (hz : Tendsto (fun n ↦ scalarL2Norm (v n)) atTop (𝓝 0))
    {D : ℕ → Fin 3 → CT → ℝ} (hD : ∀ n i, ContDiff ℝ ∞ (D n i))
    (rate : Angles) (L₁ L₂ : ℝ)
    {Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space} {κ : ℝ}
    (hκ : 0 < κ) (hBcomp : ContDiff ℝ ∞ Bcomp)
    (hell : ∀ p ∈ weylPhaseTorus, ∀ y x, κ * ‖x‖ ^ 2 ≤ inner ℝ x (Bcomp (p, y) x))
    (hsat : ∃ M, ∀ n, lpNorm (fun z : ST ↦ carrierR (carrierScale (h n) δ z.1)
      (adjointAngularFrequency z.2) • scalarSpatialFourier (scalarTransport (D n) (v n)) z)
      2 MST ≤ M)
    (htransport : GraphJoinPlateauBasicFaceLawInputs (GraphJoinPlateauLocalFace Bcomp)
      (δ := δ) (c := c) ho h v D rate L₁ L₂ Bcomp) :
    False := by
  have hlim := exists_graph_join_basic_signed_limit ho hδ hh hh₀ hv hb hz hD
    rate L₁ L₂ hκ hBcomp hell hsat
  have hzero (n : ℕ) (a : ℝ) (ha : a ≤ 0) (ξ : Space) :
      (scalarBracketFrequency ξ • scalarSpatialFourier (v n) (a, ξ) = 0) ∧
      (carrierP (fun t ↦ Real.smoothTransition (t - 1)) (carrierScale (h n) δ a) ξ •
        scalarSpatialFourier (scalarTransport (D n) (v n)) (a, ξ) = 0) :=
    graph_join_basic_signed_fields_zero_before (hv n) (hD n) (carrierScale (h n) δ) ha ξ
  obtain ⟨σ, μ, E, p, m, hσ, hE, hμ, _, _, _, hpair, hp, hm, hsplit, hmass, hd, _, hfaces⟩ :=
    GraphJoinMetricSignedLimit.exists_forward_two_scale_support hδ (fun n ↦ (hh n).1) hh₀
      (fun n a ha ξ ↦ (hzero n a ha ξ).1) (fun n a ha ξ ↦ (hzero n a ha ξ).2) hlim
  have hdirj (j : Fin 4) : ∀ᵐ x ∂μ j, ‖x.val.2.2.1‖ = 1 := by
    let instVanishCloseSymbolsLocalFinite : IsFiniteMeasure (μ j) := hμ j
    exact ae_norm_direction_eq_one_of_evaluatedWeyl_limit (μ j)
      vanishClose_one_sub_sourceCutoff_zero (fun {_} hQ ↦ hpair j hQ)
  have hdir : ∀ᵐ x ∂(p + m), ‖x.val.2.2.1‖ = 1 := by
    rw [hsplit]
    exact Measure.ae_smul_measure (ae_add_measure_iff.mpr ⟨hdirj 0, hdirj 1⟩) _
  have hball : ∀ᵐ x ∂(p + m), ‖x.val.2.1‖ ≤ outer :=
    ae_norm_le_of_basic_signed_limit ho hδ hh hh₀ hv hb hz hD rate L₁ L₂ Bcomp hsat hσ hμ hsplit
      (fun j {_} hf ↦ hpair j hf)
  obtain ⟨hp₀, hm₀⟩ := GraphJoinPlateauLocalFace.sign_measures_eq_zero hBcomp.continuous
    hc hfaces hdir hball
    (htransport σ μ p m hσ hμ hp hm hsplit hd (fun j _ hf ↦ hpair j hf))
  rw [hp₀, hm₀, measureReal_zero_apply, add_zero] at hmass
  exact (ne_of_gt (half_pos hE)) hmass.symm

end Faces

end NLW
