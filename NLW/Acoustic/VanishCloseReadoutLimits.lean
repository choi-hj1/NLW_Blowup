module

public import NLW.Acoustic.VanishCloseReadoutTests
import all NLW.Scalar.WeylPolynomialTests

/-! # Limits of the finite-scale pairings on the logarithmic faces

(8.34) and (8.13).

A matrix readout `M` on the ray coordinates which is smooth where the limiting
metric is positive need not be continuous everywhere. Under the premise that `M`
is infinitely differentiable on that region, this module constructs smooth
ambient tests with the same values on all unit-direction carrier points and
passes to the limit in the finite-scale polarized pairings of the extraction.
The actual joined-graph readout has only finite regularity; it is treated by the
approximation results of `VanishCloseReadoutApprox`.

* `GraphJoinFailureSequence.vanishClosePairing`: the finite-scale polarized
  pairing of the extraction with a compactified matrix symbol.
* `GraphJoinFailureSequence.tendsto_vanishClosePairing`: its limit for every
  smooth symbol.
* `GraphJoinFailureSequence.exists_tendsto_window_readout`: on a magnitude
  window `[a, d] ⊂ (0, ∞)` of the finite face a single limit of smooth pairings
  gives the readout of `M`. No limit in the band index is needed.
* `GraphJoinFailureSequence.exists_tendsto_band_readout`: on the band section the double limit of
  (8.34) gives the readout of `M`. Unlike `exists_actual_logBandComparisonLimit`, which asks for a
  globally continuous field and uses an indicator, it asks for smoothness of `M` only on the states
  of positive metric.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace Matrix Topology NNReal ENNReal

namespace NLW

local notation "Ray" => (Fin 11 → ℝ)
local notation "Mat₂" => Matrix (Fin 2) (Fin 2) ℂ
local notation "BandPoint" => WeylPhaseAmbient × Space × Space
local notation "Carrier" o => weylPolynomialTestSet (o + 1) (closedBall (0 : Space) 1)

/-- The trace of a smooth matrix symbol against a constant matrix is smooth. -/
theorem contDiff_trace_mul_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Q : E → Mat₂} (hQ : ∀ i j, ContDiff ℝ ∞ fun x ↦ Q x i j) (W : Mat₂) :
    ContDiff ℝ ∞ fun x ↦ Matrix.trace (Q x * W) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]
  exact (((hQ 0 0).mul contDiff_const).add ((hQ 0 1).mul contDiff_const)).add
    (((hQ 1 0).mul contDiff_const).add ((hQ 1 1).mul contDiff_const))

/-- A matrix function smooth on an open set agrees on a compact subset with a
smooth compactly supported one, which vanishes wherever the function does. -/
theorem exists_contDiff_matrix_eqOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {U K : Set E} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    {G : E → Mat₂} (hG : ∀ x ∈ U, ∀ i j, ContDiffAt ℝ ∞ (fun x ↦ G x i j) x) :
    ∃ Q : E → Mat₂, (∀ i j, ContDiff ℝ ∞ fun x ↦ Q x i j) ∧
      (∀ i j, HasCompactSupport fun x ↦ Q x i j) ∧ (∀ x ∈ K, Q x = G x) ∧
        ∀ x, G x = 0 → Q x = 0 := by
  choose q hq hqc hqK hq₀ using fun i j ↦ exists_contDiff_eqOn_of_contDiffAt hU hK hKU
    (fun x hx ↦ hG x hx i j)
  refine ⟨fun x ↦ Matrix.of fun i j ↦ q i j x, hq, hqc, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · ext i j
    exact hqK i j hx
  · ext i j
    exact hq₀ i j x (by rw [hx, Matrix.zero_apply])

/-- The unit-direction points of the carrier form a compact set. -/
theorem isCompact_vanishClose_unitCarrier (outer : ℝ) :
    IsCompact {x : WeylTestAmbient | x ∈ (Carrier outer) ∧ ‖x.2.2.1‖ = 1} := by
  have hc : IsCompact (Carrier outer) := isCompact_iff_compactSpace.mpr inferInstance
  exact hc.inter_right (isClosed_eq continuous_snd.snd.fst.norm continuous_const)

namespace GraphJoinFailureSequence

variable {δ h₀ c₀ c₁ a₀ outer : ℝ} {ho : 0 < outer} {rate : ℝ × ℝ} {L₁ L₂ : ℝ}
  {Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space}
  {F : ℝ → AdjointProfiles 3 (2 * Real.pi)}
  {g : ℝ → ℝ → ℝ → Fin 3 → Fin 3 → Space → ℝ}
  (S : GraphJoinFailureSequence δ h₀ c₀ c₁ a₀ outer ho rate L₁ L₂ Bcomp F g)

/-- The polarized pairing of the `m`-th extracted state with a compactified
matrix symbol, on the metric displacement and the transport velocity. -/
@[expose] def vanishClosePairing (Q : WeylTestAmbient → Mat₂) (m : ℕ) : ℂ :=
  polarizedCompactWeylPairing (volume : Measure ℝ) Bcomp
    (graphSourceCutoff ho (lt_add_one outer))
    (fun x ↦ 1 - graphSourceCutoff zero_lt_one one_lt_two x) Q
    (graphJoinLargeRebasedPhase rate L₁ L₂ (S.s (S.σ m)))
    (carrierScale (carrierScale (S.h (S.σ m)) δ (S.s (S.σ m))) δ)
    (fun a ↦ max 1 (Real.log (1 / carrierScale (carrierScale (S.h (S.σ m)) δ (S.s (S.σ m))) δ a)))
    (weylLpPolarization
      (graphJoinMetricSignedPair (g (S.h (S.σ m)) (S.s (S.σ m))) (F (S.h (S.σ m))) δ
        (carrierScale (S.h (S.σ m)) δ (S.s (S.σ m)))
        (levelCoordinateTest (S.u (S.σ m)) ∘ adjointTimeRebase (S.s (S.σ m)))).1
      (graphJoinSignedBracketPair (F (S.h (S.σ m))) δ (carrierScale (S.h (S.σ m)) δ (S.s (S.σ m)))
        (levelCoordinateTest (S.u (S.σ m)) ∘ adjointTimeRebase (S.s (S.σ m)))).2)

/-- Each of the four limits is carried by unit directions. -/
theorem vanishClose_ae_unit_direction_limit (j : Fin 4) : ∀ᵐ x ∂S.μ j, ‖x.val.2.2.1‖ = 1 := by
  have := S.isFiniteMeasure j
  exact ae_norm_direction_eq_one_of_evaluatedWeyl_limit (S.μ j)
    vanishClose_one_sub_sourceCutoff_zero (S.tendsto_pairing j)

/-- Lemma B.9: the polarized pairings of the extraction converge for every smooth compactified
matrix symbol. -/
theorem tendsto_vanishClosePairing {Q : WeylTestAmbient → Mat₂}
    (hQ : ∀ i j, ContDiff ℝ ∞ fun x ↦ Q x i j) :
    Tendsto (S.vanishClosePairing Q) atTop (𝓝 (∑ j, ∫ x : Carrier outer,
      Matrix.trace (Q x.val * weylPolarizationMatrix (Pi.single j 1)) ∂S.μ j)) := by
  have hfin : ∀ j, IsFiniteMeasure (S.μ j) := S.isFiniteMeasure
  have ht (j : Fin 4) := contDiff_trace_mul_const hQ (weylPolarizationMatrix (Pi.single j 1))
  exact tendsto_polarizedCompactWeylPairing S.μ (Subtype.val : (Carrier outer) → WeylTestAmbient)
    (fun j ↦ (ht j).continuous.comp continuous_subtypeVal)
    (fun j ↦ S.tendsto_pairing j (Complex.reCLM.contDiff.comp (ht j)))
    (fun j ↦ S.tendsto_pairing j (Complex.imCLM.contDiff.comp (ht j)))

/-- (8.13): a matrix readout which is smooth on the states of positive metric and vanishes off a
magnitude window is, on the finite face, a single limit of the finite-scale pairings with one smooth
symbol. The symbol has the values of the readout at every unit-direction carrier point and vanishes
off the window. -/
theorem exists_tendsto_window_readout (L : GraphJoinPlateauLimitSymbols (outer + 1))
    {a d : ℝ} (ha : 0 < a) {M : Ray → Mat₂}
    (hM : ∀ r ∈ L.positiveStates, ∀ i j, ContDiffAt ℝ ∞ (fun x ↦ M x i j) r)
    (hM₀ : ∀ r, r 10 ∉ Icc a d → M r = 0) :
    ∃ Q : WeylTestAmbient → Mat₂, (∀ i j, ContDiff ℝ ∞ fun x ↦ Q x i j) ∧
      (∀ i j, HasCompactSupport fun x ↦ Q x i j) ∧
      (∀ x, graphJoinCompactMagnitude x ∉ Icc a d → Q x = 0) ∧
      (∀ x : Carrier outer, ‖x.val.2.2.1‖ = 1 →
        Q x.val = M (graphJoinRayCoordinates graphJoinCompactMagnitude x.val)) ∧
      Tendsto (S.vanishClosePairing Q) atTop
        (𝓝 (∑ j, ∫ r, Matrix.trace (M r * weylPolarizationMatrix (Pi.single j 1))
          ∂vanishCloseFiniteMeasure outer (S.μ j) fun _ ↦ 1)) := by
  let chart := graphJoinRayCoordinates graphJoinCompactMagnitude
  let D := max d 0
  have hD : 0 ≤ D := le_max_right _ _
  let V : Set WeylTestAmbient := {x | x.2.2.1 ≠ 0 ∧ x.2.2.2.1 < 1}
  let U : Set WeylTestAmbient := V ∩ chart ⁻¹' L.positiveStates
  let K : Set WeylTestAmbient :=
    {x | x ∈ (Carrier outer) ∧ ‖x.2.2.1‖ = 1} ∩ {x | x.2.2.2.1 ≤ D / (1 + D)}
  have hV : IsOpen V := (isOpen_ne_fun continuous_snd.snd.fst continuous_const).inter
    (isOpen_lt continuous_snd.snd.snd.fst continuous_const)
  have hchart (x : WeylTestAmbient) (hx : x ∈ V) : ContDiffAt ℝ ∞ chart x :=
    contDiffAt_graphJoinRayCoordinates (contDiffAt_graphJoinCompactMagnitude hx.2) hx.1
  have hU : IsOpen U := ContinuousOn.isOpen_inter_preimage
    (fun x hx ↦ (hchart x hx).continuousAt.continuousWithinAt) hV L.isOpen_positiveStates
  have hK : IsCompact K := (isCompact_vanishClose_unitCarrier outer).inter_right
    (isClosed_le continuous_snd.snd.snd.fst continuous_const)
  have hpos (x : Carrier outer) (hx : ‖x.val.2.2.1‖ = 1) : chart x.val ∈ L.positiveStates :=
    L.rayBox_subset_positiveStates _ _
      (graphJoinRayCoordinates_mem_vanishCloseRayBox hx ⟨le_rfl, le_rfl⟩)
  have hKU : K ⊆ U := by
    rintro x ⟨⟨hxc, hxd⟩, hxu⟩
    have hx0 : x.2.2.1 ≠ 0 := norm_ne_zero_iff.mp (by rw [hxd]; exact one_ne_zero)
    have hx1 : x.2.2.2.1 < 1 := lt_of_le_of_lt hxu ((div_lt_one (by linarith)).mpr (by linarith))
    exact ⟨⟨hx0, hx1⟩, hpos ⟨x, hxc⟩ hxd⟩
  obtain ⟨Q, hQ, hQc, hQK, hQ₀⟩ := exists_contDiff_matrix_eqOn hU hK hKU
    (G := fun x ↦ M (chart x))
    (fun x hx i j ↦ (hM _ hx.2 i j).comp x (hchart x hx.1))
  have hQw (x : WeylTestAmbient) (hx : graphJoinCompactMagnitude x ∉ Icc a d) : Q x = 0 :=
    hQ₀ x (hM₀ _ hx)
  have hval (x : Carrier outer) (hx : ‖x.val.2.2.1‖ = 1) : Q x.val = M (chart x.val) := by
    by_cases hu : x.val.2.2.2.1 ≤ D / (1 + D)
    · exact hQK _ ⟨⟨x.property, hx⟩, hu⟩
    · have hout : graphJoinCompactMagnitude x.val ∉ Icc a d := by
        intro hk
        have hu' := (div_lt_iff₀ (by linarith)).mp (not_le.mp hu)
        have hx1 : x.val.2.2.2.1 ≤ 1 := x.property.2.2.2.1.2
        have hkd : x.val.2.2.2.1 / (1 - x.val.2.2.2.1) ≤ D := hk.2.trans (le_max_left _ _)
        have hka : a ≤ x.val.2.2.2.1 / (1 - x.val.2.2.2.1) := hk.1
        rcases hx1.lt_or_eq with h | h
        · have := (div_le_iff₀ (sub_pos.mpr h)).mp hkd
          nlinarith
        · rw [h, sub_self, div_zero] at hka
          linarith
      rw [hQw _ hout, hM₀ _ hout]
  refine ⟨Q, hQ, hQc, hQw, hval, ?_⟩
  suffices h : (∑ j, ∫ r, Matrix.trace (M r * weylPolarizationMatrix (Pi.single j 1))
      ∂vanishCloseFiniteMeasure outer (S.μ j) fun _ ↦ 1) = ∑ j, ∫ x : Carrier outer,
        Matrix.trace (Q x.val * weylPolarizationMatrix (Pi.single j 1)) ∂S.μ j by
    rw [h]
    exact S.tendsto_vanishClosePairing hQ
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  let T (r : Ray) := Matrix.trace (M r * weylPolarizationMatrix (Pi.single j 1))
  let q (x : Carrier outer) :=
    Matrix.trace (Q x.val * weylPolarizationMatrix (Pi.single j 1))
  have hdir := S.vanishClose_ae_unit_direction_limit j
  have hsm := measurableSet_graphJoinFiniteLogFace (outer := outer)
  have hcm : Measurable fun x : Carrier outer ↦ chart x.val :=
    (measurable_graphJoinRayCoordinates measurable_graphJoinCompactMagnitude).comp
      measurable_subtypeVal
  have hone : vanishCloseFiniteMeasure outer (S.μ j) (fun _ ↦ 1) =
      Measure.map (fun x : Carrier outer ↦ chart x.val)
        ((S.μ j).restrict (graphJoinFiniteLogFace outer)) := by
    change Measure.map _ (((S.μ j).restrict _).withDensity fun _ ↦ ((1 : ℝ≥0) : ℝ≥0∞)) = _
    rw [ENNReal.coe_one, withDensity_const, one_smul]
  have hTm : AEStronglyMeasurable T (Measure.map (fun x : Carrier outer ↦ chart x.val)
      ((S.μ j).restrict (graphJoinFiniteLogFace outer))) := by
    have hbox := vanishClose_ae_window_mem_box (outer := outer) hdir a d
    rw [hone] at hbox
    have hcont : ContinuousOn T (vanishCloseRayBox (outer + 1) a d) := fun r hr ↦ by
      have hr' := L.rayBox_subset_positiveStates a d hr
      have h (i k : Fin 2) := (hM r hr' i k).continuousAt
      simp only [T, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]
      exact ((((h 0 0).mul continuousAt_const).add ((h 0 1).mul continuousAt_const)).add
        (((h 1 0).mul continuousAt_const).add
          ((h 1 1).mul continuousAt_const))).continuousWithinAt
    have hmeas := (isCompact_vanishCloseRayBox (outer + 1) a d).isClosed.measurableSet
    have hi' := (aestronglyMeasurable_indicator_iff hmeas).mpr
      (hcont.aestronglyMeasurable hmeas (μ := Measure.map (fun x : Carrier outer ↦ chart x.val)
        ((S.μ j).restrict (graphJoinFiniteLogFace outer))))
    refine hi'.congr (hbox.mono fun r hr ↦ ?_)
    by_cases hrw : r 10 ∈ Icc a d
    · exact indicator_of_mem (hr hrw) _
    · rw [indicator_of_notMem fun h ↦ hrw (vanishCloseRayBox_magnitude h)]
      simp only [T, hM₀ r hrw, zero_mul, Matrix.trace_zero]
  rw [hone, integral_map hcm.aemeasurable hTm]
  have hzero : ∀ᵐ x ∂S.μ j, x ∉ graphJoinFiniteLogFace outer → q x = 0 := by
    filter_upwards [S.ae_faces j] with x hx hnot
    have hu : ¬ x.val.2.2.2.1 < 1 ∨ x.val.2.2.2.1 = 1 := by
      rcases hx with hl | hu
      · exact Or.inl fun h ↦ hnot ⟨hl, h⟩
      · exact Or.inr hu
    have h1 : x.val.2.2.2.1 = 1 := by
      rcases hu with hu | hu
      · exact le_antisymm x.property.2.2.2.1.2 (not_lt.mp hu)
      · exact hu
    have hk : graphJoinCompactMagnitude x.val = 0 := by
      change x.val.2.2.2.1 / (1 - x.val.2.2.2.1) = 0
      rw [h1, sub_self, div_zero]
    simp only [q, hQw x.val (by rw [hk]; exact fun h ↦ ha.not_ge h.1), zero_mul,
      Matrix.trace_zero]
  rw [← setIntegral_eq_integral_of_ae_compl_eq_zero hzero]
  exact integral_congr_ae ((ae_restrict_of_ae hdir).mono fun x hx ↦
    (congrArg (fun N ↦ Matrix.trace (N * weylPolarizationMatrix (Pi.single j 1)))
      (hval x hx)).symm)

end GraphJoinFailureSequence

section Band

open GraphJoinFailureSequence

private theorem vanishCloseReadout_floor_pos {c : ℝ} (hc : 0 < c) (q : ℝ) :
    0 < positiveMetricFloor c q := by
  unfold positiveMetricFloor
  by_cases hq : q ≤ c / 2
  · rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr hq) (by positivity)), zero_mul, add_zero]
    positivity
  · exact add_pos_of_pos_of_nonneg (by positivity)
      (mul_nonneg (Real.smoothTransition.nonneg _) (sub_nonneg.mpr (le_of_not_ge hq)))

/-- The metric normalization of the comparison point is a positive multiple of
the direction, so the ray coordinates of the band section are unchanged. -/
theorem bandReadoutChart_comparisonPoint
    (Blim : WeylPhaseAmbient × Space → Space →L[ℝ] Space) {c : ℝ} (hc : 0 < c)
    (x : WeylTestAmbient) :
    bandReadoutChart (graphJoinBandComparisonPoint Blim c x) =
      graphJoinRayCoordinates (fun _ ↦ 1) x := by
  let s := (Real.sqrt (positiveMetricFloor c ⟪x.2.2.1, Blim (x.1, x.2.1) x.2.2.1⟫_ℝ))⁻¹
  have hs : 0 < s := inv_pos.mpr (Real.sqrt_pos.2 (vanishCloseReadout_floor_pos hc _))
  have hd : ‖s • x.2.2.1‖⁻¹ • (s • x.2.2.1) = ‖x.2.2.1‖⁻¹ • x.2.2.1 := by
    rw [norm_smul, Real.norm_of_nonneg hs.le, mul_inv, smul_smul, mul_right_comm,
      inv_mul_cancel₀ hs.ne', one_mul]
  apply Function.LeftInverse.injective logFaceResolvedToRay_rayToResolved
  change logFaceRayToResolved (graphJoinRayCoordinates (fun _ ↦ 1)
    (x.1, x.2.1, s • x.2.2.1, (1, 0))) = _
  rw [logFaceRayToResolved_graphJoinRayCoordinates, logFaceRayToResolved_graphJoinRayCoordinates]
  exact Prod.ext rfl (Prod.ext rfl (Prod.ext rfl hd))

/-- The comparison point depends continuously on the carrier point. -/
theorem continuous_graphJoinBandComparisonPoint
    {Blim : WeylPhaseAmbient × Space → Space →L[ℝ] Space} (hB : Continuous Blim) {c : ℝ}
    (hc : 0 < c) : Continuous (graphJoinBandComparisonPoint Blim c) := by
  have hd : Continuous fun x : WeylTestAmbient ↦ x.2.2.1 := continuous_snd.snd.fst
  have hq : Continuous fun x : WeylTestAmbient ↦ ⟪x.2.2.1, Blim (x.1, x.2.1) x.2.2.1⟫_ℝ :=
    hd.inner ((hB.comp (continuous_fst.prodMk continuous_snd.fst)).clm_apply hd)
  have hf : Continuous (positiveMetricFloor c) := by
    unfold positiveMetricFloor
    exact continuous_const.add ((Real.smoothTransition.continuous.comp
      ((continuous_id.sub continuous_const).div_const _)).mul (continuous_id.sub continuous_const))
  exact continuous_fst.prodMk (continuous_snd.fst.prodMk
    (((Real.continuous_sqrt.comp (hf.comp hq)).inv₀ fun x ↦
      (Real.sqrt_pos.2 (vanishCloseReadout_floor_pos hc _)).ne').smul hd))

namespace GraphJoinFailureSequence

variable {δ h₀ c₀ c₁ a₀ outer : ℝ} {ho : 0 < outer} {rate : ℝ × ℝ} {L₁ L₂ : ℝ}
  {Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space}
  {F : ℝ → AdjointProfiles 3 (2 * Real.pi)}
  {g : ℝ → ℝ → ℝ → Fin 3 → Fin 3 → Space → ℝ}
  (S : GraphJoinFailureSequence δ h₀ c₀ c₁ a₀ outer ho rate L₁ L₂ Bcomp F g)

/-- (8.34), for a readout which is assumed infinitely differentiable on the states of positive
metric (premise `hM`). The actual joined-graph readout has only finite regularity; for it use the
approximation results `GraphJoinFailureSequence.vanishClose_band_readout_eq_zero` and
`GraphJoinFailureSequence.vanishCloseSignedLaw_band_of_approx`. There is a smooth compactly
supported band symbol with the values of the readout at every unit-direction comparison point. For
all band centers `n J → ∞` and widths `w J ∈ (0, 1]` its fixed-band pairings converge as `m → ∞`,
and the limits converge as `J → ∞` to the polarized readout on the band section. -/
theorem exists_tendsto_band_readout (L : GraphJoinPlateauLimitSymbols (outer + 1))
    (hBcomp : ContDiff ℝ ∞ Bcomp) {c : ℝ} (hc : 0 < c) {M : Ray → Mat₂}
    (hM : ∀ r ∈ L.positiveStates, ∀ i j, ContDiffAt ℝ ∞ (fun x ↦ M x i j) r) :
    ∃ Q : BandPoint → Mat₂, (∀ i j, ContDiff ℝ ∞ fun y ↦ Q y i j) ∧
      (∀ i j, HasCompactSupport fun y ↦ Q y i j) ∧
      (∀ x : Carrier outer, ‖x.val.2.2.1‖ = 1 →
        Q (graphJoinBandComparisonPoint Bcomp c x.val) =
          M (graphJoinRayCoordinates (fun _ ↦ 1) x.val)) ∧
      ∀ {F₀ φ₀ : ℝ → ℝ} {φ : ℝ → ℝ≥0} {b : ℝ} {n w : ℕ → ℝ}, ContDiff ℝ ∞ F₀ →
        (∀ t, F₀ t ∈ Icc 0 1) → (∀ t ≤ -1, F₀ t = 0) → (∀ t ≥ 1, F₀ t = 1) →
        ContDiff ℝ ∞ φ₀ → 0 ≤ b → (∀ t ≥ b, φ₀ t = 0) → Measurable φ → (∀ t, φ t ≤ 1) →
        (∀ t, (φ t : ℝ) = compactifyProfile φ₀ 0 t) →
        Tendsto n atTop atTop → (∀ J, 0 < w J) → (∀ᶠ J in atTop, w J ≤ 1) →
        ∃ l : ℕ → ℝ, (∀ J, Tendsto (fun m ↦ (S.vanishClosePairing
            (logBandSmoothCompactMatrix Bcomp F₀ φ₀ c (n J) (w J) Q) m).re) atTop (𝓝 (l J))) ∧
          Tendsto l atTop (𝓝 (∑ j, ∫ r, Matrix.trace (M r *
            weylPolarizationMatrix (Pi.single j 1)) ∂vanishCloseBandMeasure outer (S.μ j) φ).re) := by
  have hfin : ∀ j, IsFiniteMeasure (S.μ j) := S.isFiniteMeasure
  let P := graphJoinBandComparisonPoint Bcomp c
  have hP : Continuous P := continuous_graphJoinBandComparisonPoint hBcomp.continuous hc
  let V : Set BandPoint := {y | y.2.2 ≠ 0}
  let U : Set BandPoint := V ∩ bandReadoutChart ⁻¹' L.positiveStates
  let K : Set BandPoint := P '' {x | x ∈ (Carrier outer) ∧ ‖x.2.2.1‖ = 1}
  have hV : IsOpen V := isOpen_ne_fun continuous_snd.snd continuous_const
  have hchart (y : BandPoint) (hy : y ∈ V) : ContDiffAt ℝ ∞ bandReadoutChart y := by
    have hi : ContDiffAt ℝ ∞ (fun y : BandPoint ↦
        ((y.1, y.2.1, y.2.2, ((1 : ℝ), (0 : ℝ))) : WeylTestAmbient)) y :=
      (contDiff_fst.prodMk (contDiff_snd.fst.prodMk
        (contDiff_snd.snd.prodMk contDiff_const))).contDiffAt
    exact (contDiffAt_graphJoinRayCoordinates (κ := fun _ ↦ 1)
      (x := (y.1, y.2.1, y.2.2, ((1 : ℝ), (0 : ℝ)))) contDiffAt_const hy).comp y hi
  have hU : IsOpen U := ContinuousOn.isOpen_inter_preimage
    (fun y hy ↦ (hchart y hy).continuousAt.continuousWithinAt) hV L.isOpen_positiveStates
  have hK : IsCompact K := (isCompact_vanishClose_unitCarrier outer).image hP
  have hKU : K ⊆ U := by
    rintro _ ⟨x, ⟨hxc, hxd⟩, rfl⟩
    refine ⟨?_, ?_⟩
    · exact smul_ne_zero (inv_ne_zero (Real.sqrt_pos.2 (vanishCloseReadout_floor_pos hc _)).ne')
        (norm_ne_zero_iff.mp (by rw [hxd]; exact one_ne_zero))
    · change bandReadoutChart (graphJoinBandComparisonPoint Bcomp c x) ∈ L.positiveStates
      rw [bandReadoutChart_comparisonPoint Bcomp hc x]
      exact L.rayBox_subset_positiveStates 1 1 (graphJoinRayCoordinates_mem_vanishCloseRayBox
        (x := ⟨x, hxc⟩) hxd ⟨le_rfl, le_rfl⟩)
  obtain ⟨Q, hQ, hQc, hQK, -⟩ := exists_contDiff_matrix_eqOn hU hK hKU
    (G := fun y ↦ M (bandReadoutChart y))
    (fun y hy i j ↦ (hM _ hy.2 i j).comp y (hchart y hy.1))
  have hval (x : Carrier outer) (hx : ‖x.val.2.2.1‖ = 1) :
      Q (P x.val) = M (graphJoinRayCoordinates (fun _ ↦ 1) x.val) := by
    rw [hQK _ ⟨x.val, ⟨x.property, hx⟩, rfl⟩, bandReadoutChart_comparisonPoint Bcomp hc]
  refine ⟨Q, hQ, hQc, hval, ?_⟩
  intro F₀ φ₀ φ b n w hF hF₀ hFl hFr hφ₀ hb hφr hφ hφ₁ hφe hn hw hw₁
  let t (j : Fin 4) (y : BandPoint) := Matrix.trace (Q y * weylPolarizationMatrix (Pi.single j 1))
  have ht (j : Fin 4) : ContDiff ℝ ∞ (t j) := contDiff_trace_mul_const hQ _
  have htb (j : Fin 4) : ∃ C, ∀ y, ‖t j y‖ ≤ C := by
    choose C hC using fun i k ↦ (hQc i k).exists_bound_of_continuous (hQ i k).continuous
    let W := weylPolarizationMatrix (Pi.single j (1 : ℝ))
    refine ⟨(C 0 0 * ‖W 0 0‖ + C 0 1 * ‖W 1 0‖) + (C 1 0 * ‖W 0 1‖ + C 1 1 * ‖W 1 1‖), fun y ↦ ?_⟩
    have hm (i k l : Fin 2) : ‖Q y i k * W k l‖ ≤ C i k * ‖W k l‖ := by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hC i k y) (norm_nonneg _)
    simp only [t, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]
    exact (norm_add_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add (hm 0 0 0) (hm 0 1 0)))
      ((norm_add_le _ _).trans (add_le_add (hm 1 0 1) (hm 1 1 1))))
  choose C hC using htb
  refine ⟨logBandComparisonLimit S.μ Bcomp c F₀ φ₀ n w Q Subtype.val, fun J ↦ ?_, ?_⟩
  · have hq (j : Fin 4) : ContDiff ℝ ∞ fun x ↦ Matrix.trace
        (logBandSmoothCompactMatrix Bcomp F₀ φ₀ c (n J) (w J) Q x *
          weylPolarizationMatrix (Pi.single j 1)) := by
      simp only [trace_logBandSmoothCompactMatrix_mul]
      exact contDiff_logBandSmoothCompactTest hc (hw J) hb hBcomp hF hφ₀ hFr hφr (ht j)
    have h := tendsto_polarizedCompactWeylPairing S.μ
      (Subtype.val : (Carrier outer) → WeylTestAmbient)
      (fun j ↦ (hq j).continuous.comp continuous_subtypeVal)
      (fun j ↦ S.tendsto_pairing j (Complex.reCLM.contDiff.comp (hq j)))
      (fun j ↦ S.tendsto_pairing j (Complex.imCLM.contDiff.comp (hq j)))
    simp only [trace_logBandSmoothCompactMatrix_mul] at h
    exact Complex.continuous_re.continuousAt.tendsto.comp h
  · have hPm : Measurable fun x : Carrier outer ↦ P x.val := hP.measurable.comp measurable_subtypeVal
    have hcm : Measurable fun x : Carrier outer ↦ graphJoinRayCoordinates (fun _ ↦ 1) x.val :=
      (measurable_graphJoinRayCoordinates measurable_const).comp measurable_subtypeVal
    have hlim := tendsto_logBandComparisonLimit S.μ n w Q
      (Subtype.val : (Carrier outer) → WeylTestAmbient)
      (fun x ↦ x.property.2.2.2.1.2) measurable_carrier_u (fun x ↦ φ x.val.2.2.2.2)
      (hφ.comp measurable_carrier_l) (fun x ↦ NNReal.coe_le_coe.mpr (hφ₁ _))
      (fun x ↦ hφe _) (fun x ↦ P x.val) hPm (fun _ ↦ .of_forall fun _ ↦ rfl)
      (fun j ↦ (ht j).continuous.measurable) C hC hn hw hw₁ hF.continuous.measurable
      (fun t ↦ (hF₀ t).1) (fun t ↦ (hF₀ t).2) hFl
    refine hlim.congr' (.of_forall fun _ ↦ rfl) |>.trans (le_of_eq ?_)
    congr 2
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    let T (r : Ray) := Matrix.trace (M r * weylPolarizationMatrix (Pi.single j 1))
    have hdir := S.vanishClose_ae_unit_direction_limit j
    have hsm := measurableSet_graphJoinInfiniteFrequencyFace (outer := outer)
    have hφm : Measurable fun x : Carrier outer ↦ (φ x.val.2.2.2.2 : ℝ≥0∞) :=
      (hφ.comp measurable_carrier_l).coe_nnreal_ennreal
    have hbox : ∀ᵐ r ∂vanishCloseBandMeasure outer (S.μ j) φ,
        r ∈ vanishCloseRayBox (outer + 1) 1 1 :=
      vanishClose_ae_mem_rescaled hsm hcm (hφ.comp measurable_carrier_l)
        (isCompact_vanishCloseRayBox _ _ _).isClosed
        (hdir.mono fun _ hx _ _ ↦ graphJoinRayCoordinates_mem_vanishCloseRayBox hx ⟨le_rfl, le_rfl⟩)
    have hTm : AEStronglyMeasurable T (vanishCloseBandMeasure outer (S.μ j) φ) := by
      have hcont : ContinuousOn T (vanishCloseRayBox (outer + 1) 1 1) := fun r hr ↦ by
        have h (i k : Fin 2) := (hM r (L.rayBox_subset_positiveStates 1 1 hr) i k).continuousAt
        simp only [T, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]
        exact ((((h 0 0).mul continuousAt_const).add ((h 0 1).mul continuousAt_const)).add
          (((h 1 0).mul continuousAt_const).add
            ((h 1 1).mul continuousAt_const))).continuousWithinAt
      have hmeas := (isCompact_vanishCloseRayBox (outer + 1) 1 1).isClosed.measurableSet
      exact ((aestronglyMeasurable_indicator_iff hmeas).mpr
        (hcont.aestronglyMeasurable hmeas)).congr (hbox.mono fun r hr ↦ indicator_of_mem hr _)
    refine (integral_map hPm.aemeasurable (ht j).continuous.aestronglyMeasurable).trans ?_
    refine Eq.trans ?_ (integral_map hcm.aemeasurable hTm).symm
    refine integral_congr_ae ?_
    have h₁ : ∀ᵐ x ∂((S.μ j).restrict (graphJoinInfiniteFrequencyFace outer)).withDensity
        (fun x ↦ (φ x.val.2.2.2.2 : ℝ≥0∞)), ‖x.val.2.2.1‖ = 1 :=
      (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_of_ae hdir)
    exact h₁.mono fun x hx ↦
      congrArg (fun N ↦ Matrix.trace (N * weylPolarizationMatrix (Pi.single j 1))) (hval x hx)

end GraphJoinFailureSequence

end Band

end NLW
