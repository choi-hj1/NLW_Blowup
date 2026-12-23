module

public import NLW.Acoustic.VanishCloseLowCopyFast
public import NLW.Acoustic.VanishCloseOrderedFace
import all NLW.Acoustic.VanishCloseOrderedFace
import all NLW.Scalar.WeylPolynomialTests

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Face data with the low system of the actual oscillator

Lemma 8.11, Proposition 7.1 and Corollary 7.2. The two low copies are the slow marginals of the
fast-angle limits of the low system. Their mass identity and their two transport laws are theorems.
The phase is the Bloch phase of the oscillator, with `|ν' - 1| ≤ Cβ α` for a numerical `Cβ`; so
class (ii) has control within `4 Cβ α` of a fixed one of `± √(1 + 2 α)` below the threshold, as in
the paper.

The orientation and the weighted geometry of class (ii) are required on a set of states which
contains all complete class (ii) paths. In the packet region the slope of the radial cosine has a
sign only along complete paths, by Lemma 7.5.

The field `band_law`, the law with weight one on the whole face `k = ∞`, is an assumption stronger
than (8.14) in step 2 of the proof of Proposition 8.1; the conclusions here are conditional on it.

* `GraphJoinPlateauLowCopyFaceData`: the data.
* `GraphJoinPlateauLowCopyFaceData.exists_position_eq_zero`: the position measure is zero, for an
  odd exponent above a numerical bound.
* `GraphJoinPlateauLowCopyFace.exists_sign_measures_eq_zero`: the extracted sign measures vanish.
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
`M`, `C₀`, `Cβ` are parameters, not fields. The field `band_law` assumes more than step 2 of the
proof of Proposition 8.1 gives. -/
structure GraphJoinPlateauLowCopyFaceData (M C₀ Cβ : ℝ) (q : ℕ)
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
  /-- The signed law on the whole face `k = ∞`, with weight one. This is an additional assumption,
  stronger than step 2 of the proof of Proposition 8.1: the paper's identity there, (8.14), carries
  the weight `φ(l)` (`χ₀(k̂)` in the paper), supported in `l ≤ 2 l₀`, and the remaining part `l > 0`
  is treated by (8.13) with `l` as a variable (separate copies for `l > 10`). Neither step is
  carried out here. -/
  band_law : vanishCloseSignedLaw (symbols.field δ c)
    (vanishCloseBandMeasure outer position fun _ ↦ 1)
    (vanishCloseBandMeasure outer (current true) fun _ ↦ 1)
    (vanishCloseBandMeasure outer (current false) fun _ ↦ 1)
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
  /-- Class (i) of Proposition 7.1 over the closed ball of the tests. -/
  paths : ∀ lo hi, 0 < lo → lo ≤ hi → hi ≤ M * lo →
    vanishCloseControlledBoxGeometry (symbols.mono (le_add_of_nonneg_right zero_le_one) :
      GraphJoinPlateauLimitSymbols outer) δ C₀ lo hi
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

namespace GraphJoinPlateauLowCopyFaceData

/-- Corollary 7.2: for a numerical bound `p₀` on the exponent and a numerical `Cβ`, the position
measure of the face data is zero. The low window `0 ≤ k ≤ n₀` is excluded by class (ii) on the two
low copies, the gap windows and the face `k = ∞` by class (i). -/
theorem exists_position_eq_zero : ∃ p₀ : ℕ, ∃ Cβ : ℝ, 0 < Cβ ∧
    ∀ {M C₀ outer δ c : ℝ} {q : ℕ} {Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space}
      {p m : Measure (Carrier outer)}
      (D : GraphJoinPlateauLowCopyFaceData M C₀ Cβ q Bcomp outer δ c p m),
      p₀ ≤ q → Odd q → 0 ≤ oscillatorAlpha q → 1 ≤ M → 4 / 3 ≤ C₀ → δ < 1 → 3 / 4 ≤ c →
      (∀ᵐ x ∂((p + m).map (vanishCloseRescale D.symbols Bcomp)),
        x.val.2.2.2.2 = 0 ∨ x.val.2.2.2.1 = 1) →
      (∀ᵐ x ∂((p + m).map (vanishCloseRescale D.symbols Bcomp)), ‖x.val.2.2.1‖ = 1) →
      (∀ᵐ x ∂((p + m).map (vanishCloseRescale D.symbols Bcomp)), ‖x.val.2.1‖ ≤ outer) →
      D.position = 0 := by
  obtain ⟨n₁, hlaws⟩ := exists_vanishCloseLowFast_laws
  obtain ⟨n₂, Cβ, hCβ, hband⟩ := exists_small_oscillator_regular_band
  refine ⟨max n₁ n₂, Cβ, hCβ, ?_⟩
  intro M C₀ outer δ c q Bcomp p m D hq hodd hα hM hC₀ hδ hc hfaces hdir hball
  have := D.finite_position
  have := D.finite_current
  have := isFiniteMeasure_vanishCloseLowCopies D.low.finite
  have hπ := Real.two_pi_pos
  have hthr : (0 : ℝ) < classTwoThreshold := by norm_num [classTwoThreshold]
  have hC₀' : 0 ≤ C₀ := by linarith only [hC₀]
  have hcδ : δ < 2 * c := by linarith only [hδ, hc]
  let L : GraphJoinPlateauLimitSymbols outer := D.symbols.mono (le_add_of_nonneg_right zero_le_one)
  let k : Ray → ℝ := fun x ↦ 2 * Real.pi * x 10
  let Y : Bool → Measure Ray := vanishCloseLowCopies D.low.η
  let F (μ : Measure (Carrier outer)) : Measure Ray := vanishCloseFiniteMeasure outer μ fun _ ↦ 1
  let J (s : Bool) : Measure Ray := F (D.current s)
  have hs := measurableSet_graphJoinFiniteLogFace (outer := outer)
  have hs' : MeasurableSet (graphJoinInfiniteFrequencyFace outer) :=
    measurableSet_graphJoinInfiniteFrequencyFace
  have he := GraphJoinPlateauOrderedFaceData.measurable_coordinates (outer := outer)
    measurable_graphJoinCompactMagnitude
  have h10 : Measurable fun x : Ray ↦ x 10 := measurable_pi_apply 10
  have hkm : Measurable k := h10.const_mul _
  have hF (μ : Measure (Carrier outer)) [IsFiniteMeasure μ] : IsFiniteMeasure (F μ) :=
    isFiniteMeasure_logFaceRescaledMeasure _ _ (fun _ ↦ le_rfl)
  have := hF D.position
  have hJf (s : Bool) : IsFiniteMeasure (J s) := hF (D.current s)
  have hnw (j : ℕ) : 0 < D.n j - D.w j :=
    pos_of_mul_pos_right (hthr.trans_le (D.threshold_le j)) hπ.le
  have hn (j : ℕ) : 0 < D.n j := by linarith only [hnw j, D.width_pos j]
  have hlow {x : Ray} (hx : k x < classTwoThreshold) (j : ℕ) : x 10 < D.n j - D.w j :=
    lt_of_mul_lt_mul_left (hx.trans_le (D.threshold_le j)) hπ.le
  -- the phase and the laws of the low copies
  obtain ⟨_, hβ₀, _, _, ⟨a, u, ha, hu, hβs, _, hβb⟩, hβα⟩ := hband ((le_max_right _ _).trans hq)
    hodd D.hasDerivAt_P D.hasDerivAt_g D.pos_P.ne' D.even_P D.antiperiodic_P
  obtain ⟨hmass, hlow_law⟩ := hlaws ((le_max_left _ _).trans hq) hodd D.hasDerivAt_P D.hasDerivAt_g
    D.pos_P D.even_P D.antiperiodic_P (hF D.position) D.low
  have hYbox (s : Bool) : ∀ᵐ x ∂Y s, x ∈ vanishCloseRayBox outer 0 (D.n 0) := by
    refine (ae_map_iff measurable_fst.aemeasurable
      (isCompact_vanishCloseRayBox outer 0 (D.n 0)).isClosed.measurableSet).mpr ?_
    cases s
    · exact D.low.mem 1
    · exact D.low.mem 0
  -- transfer of the support properties to the position measure and the current
  have hbox {μ : Measure (Carrier outer)}
      (hμ : μ ≪ (p + m).map (vanishCloseRescale D.symbols Bcomp)) (a d : ℝ) :
      ∀ᵐ y ∂F μ, y 10 ∈ Icc a d → y ∈ vanishCloseRayBox outer a d :=
    GraphJoinFailureSequence.vanishClose_ae_window_mem_ball_box_slot
      measurable_graphJoinCompactMagnitude (hdir.filter_mono hμ.ae_le)
      (hball.filter_mono hμ.ae_le) a d
  have hgap {μ : Measure (Carrier outer)}
      (hμ : μ ≪ (p + m).map (vanishCloseRescale D.symbols Bcomp)) (j : ℕ) :
      ∀ᵐ y ∂F μ, 2 * D.w j ≤ |y 10 - D.n j| :=
    vanishClose_ae_gap_finiteMeasure ((D.gap j).filter_mono hμ.ae_le)
  have hdom {B : Set Ray} (hB : MeasurableSet B) (hBk : ∀ x ∈ B, classTwoThreshold ≤ k x) :
      |(J true).real B - (J false).real B| ≤ C₀ * (F D.position).real B := by
    simp only [J, F, rescaled_one_real _ he hB]
    exact D.domination _ ((he hB).inter hs) fun x hx _ ↦ hBk _ hx.1
  -- the closed low window
  let E₀ : Set Ray := {x | x 10 ≤ D.n 0}
  have hE₀ : MeasurableSet E₀ := measurableSet_le h10 measurable_const
  have hlowE : {x : Ray | k x < classTwoThreshold} ⊆ E₀ := fun x hx ↦ by
    have h := hlow hx 0
    change x 10 ≤ D.n 0
    linarith only [h, D.width_pos 0]
  have hSm : MeasurableSet {x : Ray | k x < classTwoThreshold} :=
    measurableSet_lt hkm measurable_const
  let χ₀ (t : ℝ) : ℝ := Real.smoothTransition ((D.n 0 + D.w 0 - t) / D.w 0)
  have hχ₀ : ContDiff ℝ ∞ χ₀ :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _)
  have hχ₀1 {t : ℝ} (ht : t ≤ D.n 0) : χ₀ t = 1 := Real.smoothTransition.one_of_one_le
    ((one_le_div (D.width_pos 0)).mpr (by linarith only [ht]))
  have hχ₀0 {t : ℝ} (ht : D.n 0 + D.w 0 ≤ t) : χ₀ t = 0 := Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) (D.width_pos 0).le)
  have hcut₀ {μ : Measure (Carrier outer)}
      (hμ : μ ≪ (p + m).map (vanishCloseRescale D.symbols Bcomp)) :
      ∀ᵐ x ∂F μ, (x ∈ E₀ → χ₀ (x 10) = 1) ∧ (x ∉ E₀ → χ₀ (x 10) = 0) :=
    (hgap hμ 0).mono fun x hx ↦ ⟨fun h ↦ hχ₀1 h, fun h ↦ hχ₀0 (by
      have h' : D.n 0 < x 10 := lt_of_not_ge h
      rw [abs_of_pos (sub_pos.mpr h')] at hx
      linarith only [hx, D.width_pos 0])⟩
  have hjoin₀ (s : Bool) : ∀ᵐ x ∂lowSignJoinCurrent k Y J s,
      (x ∈ E₀ → χ₀ (x 10) = 1) ∧ (x ∉ E₀ → χ₀ (x 10) = 0) := by
    unfold lowSignJoinCurrent lowSheetDiagonal
    refine ae_add_measure_iff.mpr ⟨(ae_restrict_mem hSm).mono fun x hx ↦ ?_,
      ae_restrict_of_ae (hcut₀ (D.current_ac s))⟩
    exact ⟨fun h ↦ hχ₀1 h, fun h ↦ absurd (hlowE hx) h⟩
  have hlaw₀ := signedLaw_restrict D.joined_law hE₀ hχ₀
    (fun _ ↦ Real.smoothTransition.nonneg _) (fun _ ↦ Real.smoothTransition.le_one _)
    (d := D.n 0 + D.w 0) (fun t ht ↦ hχ₀0 ht.le) (hcut₀ D.position_ac) (hjoin₀ true) (hjoin₀ false)
  have hcur₀ (s : Bool) : (lowSignJoinCurrent k Y J s).restrict E₀ =
      lowSignJoinCurrent k Y (fun s ↦ (J s).restrict E₀) s := by
    rw [lowSignJoinCurrent, Measure.restrict_add, lowSheetDiagonal, Measure.restrict_restrict hE₀,
      inter_eq_self_of_subset_right hlowE, Measure.restrict_comm hE₀]
    rfl
  have hboxE {μ : Measure (Carrier outer)}
      (hμ : μ ≪ (p + m).map (vanishCloseRescale D.symbols Bcomp)) :
      ∀ᵐ x ∂(F μ).restrict E₀, x ∈ vanishCloseRayBox outer 0 (D.n 0) := by
    rw [ae_restrict_iff' hE₀]
    filter_upwards [hbox hμ 0 (D.n 0), GraphJoinPlateauOrderedFaceData.ae_magnitude_nonneg μ]
      with x hx hx₀ hxE
    exact hx ⟨hx₀, hxE⟩
  have hsub {r : ℝ} (hr : r ∈ Icc 0 classTwoThreshold) : r ∈ Ioo a u :=
    ⟨ha.trans_le hr.1, (show r ≤ 1 / 8 from hr.2).trans_lt hu⟩
  have hlow₀ : ((F D.position).restrict E₀) {x : Ray | 2 * Real.pi * x 10 ≤ 2 * Real.pi * D.n 0} =
      0 := by
    refine L.lowWindow_measure_eq_zero_of_growth (Y := Y) (J := fun s ↦ (J s).restrict E₀)
      (δ := δ) (c := c) (N := D.n 0) (w₀ := 2 * Real.pi * (2 * D.w 0)) (C := C₀)
      (α := oscillatorAlpha q) (D := Cβ * oscillatorAlpha q) (a := a) (u := u) hπ
      (hboxE D.position_ac) hYbox (fun s ↦ hboxE (D.current_ac s)) ha hu hβs hβ₀
      (fun r hr ↦ (hβb r (hsub hr)).2.1) (fun r hr ↦ (hβα r hr).2.2.2.2.1) hC₀
      (fun B hB hBk ↦ ?_) ?_ hlow_law (fun f hf _ ↦ ?_) (by positivity [D.width_pos 0]) ?_
      D.rate_ne_zero (fun x v hpath ↦ ?_)
    · simp only [measureReal_restrict_apply hB]
      exact hdom (hB.inter hE₀) fun x hx ↦ hBk hx.1
    · rw [Measure.restrict_restrict hSm, inter_eq_self_of_subset_left hlowE]
      exact hmass
    · have h := hlaw₀ f hf
      rw [hcur₀, hcur₀] at h
      exact h
    · refine measure_eq_zero_iff_ae_notMem.mpr (ae_restrict_of_ae ?_)
      filter_upwards [hgap D.position_ac 0] with x hx hlt
      change |2 * Real.pi * x 10 - 2 * Real.pi * D.n 0| < _ at hlt
      rw [← mul_sub, abs_mul, abs_of_pos hπ] at hlt
      exact hx.not_gt (lt_of_mul_lt_mul_left hlt hπ.le)
    · exact L.classTwo_growth_of_confined D.states_subset D.confined D.geometry hδ
        (Real.one_le_sqrt.mpr (by linarith only [hα])) hc hpath
  have hzero₀ : D.position {x | x ∈ graphJoinFiniteLogFace outer ∧
      graphJoinCompactMagnitude x.val ≤ D.n 0} = 0 := by
    have hset : {x : Ray | 2 * Real.pi * x 10 ≤ 2 * Real.pi * D.n 0} = E₀ :=
      Set.ext fun x ↦ mul_le_mul_iff_right₀ hπ
    rw [hset, Measure.restrict_apply hE₀, inter_self] at hlow₀
    rw [rescaled_one_apply _ he hE₀] at hlow₀
    refine measure_mono_null ?_ hlow₀
    intro x hx
    exact ⟨hx.2, hx.1⟩
  -- the gap windows
  have hzero (j : ℕ) : D.position {x | x ∈ graphJoinFiniteLogFace outer ∧
      graphJoinCompactMagnitude x.val ∈ Icc (D.n j) (D.n (j + 1))} = 0 := by
    let E : Set Ray := {x | x 10 ∈ Icc (D.n j) (D.n (j + 1))}
    have hE : MeasurableSet E := measurableSet_Icc.preimage h10
    have hEk (x : Ray) (hx : x ∈ E) : classTwoThreshold ≤ k x :=
      (D.threshold_le j).trans (mul_le_mul_of_nonneg_left
        (by linarith only [hx.1, D.width_pos j]) hπ.le)
    let χ (t : ℝ) : ℝ := (vanishCloseGapCutoff D.n D.w j t : ℝ)
    have hχ1 {t : ℝ} (ht : t ∈ Icc (D.n j) (D.n (j + 1))) : χ t = 1 := by
      change ((vanishCloseGapCutoff D.n D.w j t : ℝ≥0) : ℝ) = 1
      rw [vanishCloseGapCutoff_eq_one D.width_pos ht, NNReal.coe_one]
    have hχ0 {t : ℝ} (ht : t ∉ Icc (D.n j - D.w j) (D.n (j + 1) + D.w (j + 1))) : χ t = 0 :=
      NNReal.coe_eq_zero.mpr (by_contra fun h ↦
        ht (mem_Icc_of_vanishCloseGapCutoff_ne_zero D.width_pos h))
    have hcut {μ : Measure (Carrier outer)}
        (hμ : μ ≪ (p + m).map (vanishCloseRescale D.symbols Bcomp)) :
        ∀ᵐ x ∂F μ, (x ∈ E → χ (x 10) = 1) ∧ (x ∉ E → χ (x 10) = 0) := by
      filter_upwards [hgap hμ j, hgap hμ (j + 1)] with x h₁ h₂
      refine ⟨fun h ↦ hχ1 h, fun h ↦ hχ0 fun h' ↦ h ⟨?_, ?_⟩⟩
      · by_contra hlt
        rw [abs_of_neg (sub_neg.mpr (lt_of_not_ge hlt))] at h₁
        linarith only [h₁, h'.1, D.width_pos j]
      · by_contra hlt
        rw [abs_of_pos (sub_pos.mpr (lt_of_not_ge hlt))] at h₂
        linarith only [h₂, h'.2, D.width_pos (j + 1)]
    have hjoin (s : Bool) : ∀ᵐ x ∂lowSignJoinCurrent k Y J s,
        (x ∈ E → χ (x 10) = 1) ∧ (x ∉ E → χ (x 10) = 0) := by
      unfold lowSignJoinCurrent lowSheetDiagonal
      refine ae_add_measure_iff.mpr ⟨(ae_restrict_mem hSm).mono fun x hx ↦ ?_,
        ae_restrict_of_ae (hcut (D.current_ac s))⟩
      exact ⟨fun h ↦ hχ1 h, fun _ ↦ hχ0 fun h ↦ (hlow hx j).not_ge h.1⟩
    have hlaw := signedLaw_restrict D.joined_law hE (contDiff_vanishCloseGapCutoff D.n D.w j)
      (fun _ ↦ NNReal.coe_nonneg _)
      (fun t ↦ (congrFun (coe_vanishCloseGapCutoff D.n D.w j) t).trans_le
        (vanishClose_physicalLogCutoff_le_one _ _ _ _ _))
      (d := D.n (j + 1) + D.w (j + 1)) (fun t ht ↦ hχ0 fun h ↦ h.2.not_gt ht)
      (hcut D.position_ac) (hjoin true) (hjoin false)
    have hcur (s : Bool) : (lowSignJoinCurrent k Y J s).restrict E = (J s).restrict E := by
      have h₁ : E ∩ {x | k x < classTwoThreshold} = ∅ :=
        eq_empty_iff_forall_notMem.mpr fun x hx ↦ (hEk x hx.1).not_gt hx.2
      have h₂ : E ∩ {x | classTwoThreshold ≤ k x} = E := inter_eq_self_of_subset_left hEk
      rw [lowSignJoinCurrent, Measure.restrict_add, lowSheetDiagonal, Measure.restrict_restrict hE,
        Measure.restrict_restrict hE, h₁, h₂, Measure.restrict_empty, zero_add]
    rw [hcur, hcur] at hlaw
    have hboxj {μ : Measure (Carrier outer)}
        (hμ : μ ≪ (p + m).map (vanishCloseRescale D.symbols Bcomp)) :
        ∀ᵐ x ∂(F μ).restrict E, x ∈ vanishCloseRayBox outer (D.n j) (D.n (j + 1)) :=
      (ae_restrict_iff' hE).mpr (hbox hμ _ _)
    have hz : (F D.position).restrict E = 0 := by
      refine L.box_measure_eq_zero_of_signedLaw (hn j) hcδ hC₀' (hboxj D.position_ac)
        (hboxj (D.current_ac true)) (hboxj (D.current_ac false)) (fun B hB ↦ ?_) hlaw
        (D.paths _ _ (hn j) (D.monotone_center (Nat.le_succ j)) ?_)
      · simp only [measureReal_restrict_apply hB]
        exact hdom (hB.inter hE) fun x hx ↦ hEk x hx.2
      · have h := mul_nonneg (zero_le_one.trans hM) (D.width_pos j).le
        linarith only [D.window_ratio j, D.width_pos (j + 1), h]
    have hz' := Measure.restrict_eq_zero.mp hz
    rw [rescaled_one_apply _ he hE] at hz'
    refine measure_mono_null ?_ hz'
    intro x hx
    exact ⟨hx.2, hx.1⟩
  -- the face `k = ∞`
  have hzero' : D.position (graphJoinInfiniteFrequencyFace outer) = 0 := by
    let G (μ : Measure (Carrier outer)) : Measure Ray := vanishCloseBandMeasure outer μ fun _ ↦ 1
    have he₁ := GraphJoinPlateauOrderedFaceData.measurable_coordinates (outer := outer)
      (κ := fun _ ↦ 1) measurable_const
    have hG (μ : Measure (Carrier outer)) [IsFiniteMeasure μ] : IsFiniteMeasure (G μ) :=
      isFiniteMeasure_logFaceRescaledMeasure _ _ (fun _ ↦ le_rfl)
    have := hG D.position
    have := hG (D.current true)
    have := hG (D.current false)
    have hboxG {μ : Measure (Carrier outer)}
        (hμ : μ ≪ (p + m).map (vanishCloseRescale D.symbols Bcomp)) :
        ∀ᵐ x ∂G μ, x ∈ vanishCloseRayBox outer 1 1 :=
      vanishClose_ae_mem_rescaled hs' he₁ measurable_const
        (isCompact_vanishCloseRayBox _ _ _).isClosed
        (((hdir.and hball).filter_mono hμ.ae_le).mono fun x hx _ _ ↦
          graphJoinRayCoordinates_mem_vanishCloseRayBox_of_norm_le hx.1 hx.2 ⟨le_rfl, le_rfl⟩)
    have hz : G D.position = 0 := by
      refine L.box_measure_eq_zero_of_signedLaw zero_lt_one hcδ hC₀' (hboxG D.position_ac)
        (hboxG (D.current_ac true)) (hboxG (D.current_ac false)) (fun B hB ↦ ?_) D.band_law
        (D.paths 1 1 zero_lt_one le_rfl (by linarith only [hM]))
      simp only [G, rescaled_one_real _ he₁ hB]
      refine D.domination _ ((he₁ hB).inter hs') fun x hx hxf ↦ ?_
      exact absurd (show x.val.2.2.2.1 = 1 from hx.2) hxf.2.ne
    have hz' : G D.position univ = 0 := by rw [hz]; rfl
    rwa [rescaled_one_apply _ he₁ MeasurableSet.univ, preimage_univ, univ_inter] at hz'
  -- the three parts cover the faces
  have hnull : ∀ᵐ x ∂D.position, False := by
    filter_upwards [hfaces.filter_mono D.position_ac.ae_le,
      measure_eq_zero_iff_ae_notMem.mp hzero₀, measure_eq_zero_iff_ae_notMem.mp hzero',
      ae_all_iff.mpr fun j ↦ measure_eq_zero_iff_ae_notMem.mp (hzero j)] with x hx h₀ h₁ h₂
    have hmem : x.val ∈ weylPhaseTorus ×ˢ (closedBall (0 : Space) (outer + 1) ×ˢ
      (closedBall (0 : Space) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))) := x.property
    have hu : x.val.2.2.2.1 ≠ 1 := h₁
    have hxf : x ∈ graphJoinFiniteLogFace outer :=
      ⟨hx.resolve_right hu, lt_of_le_of_ne hmem.2.2.2.1.2 hu⟩
    have hex : ∃ i, graphJoinCompactMagnitude x.val < D.n i := D.unbounded_center _
    have hi₀ : Nat.find hex ≠ 0 := fun h ↦ h₀ ⟨hxf, by
      have h' := Nat.find_spec hex
      rw [h] at h'
      exact h'.le⟩
    obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hi₀
    refine h₂ j ⟨hxf, le_of_not_gt (Nat.find_min hex (by omega)), ?_⟩
    have h' := Nat.find_spec hex
    rw [hj] at h'
    exact h'.le
  rw [ae_iff] at hnull
  exact Measure.measure_univ_eq_zero.mp (by simpa only [not_false_eq_true, ofPred_true] using hnull)

end GraphJoinPlateauLowCopyFaceData

end Data

section Face

/-- The face data, required only for finite sign measures carried by the faces and by unit directions
over the closed ball of the tests. These properties of the extractions are proved. -/
@[expose] def GraphJoinPlateauLowCopyFace (M C₀ Cβ : ℝ) (q : ℕ)
    (Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space) (o d c : ℝ)
    (p m : Measure (Carrier o)) : Prop :=
  IsFiniteMeasure p → IsFiniteMeasure m →
    (∀ᵐ x ∂(p + m), x.val.2.2.2.2 = 0 ∨ x.val.2.2.2.1 = 1) →
    (∀ᵐ x ∂(p + m), ‖x.val.2.2.1‖ = 1) → (∀ᵐ x ∂(p + m), ‖x.val.2.1‖ ≤ o) →
    Nonempty (GraphJoinPlateauLowCopyFaceData M C₀ Cβ q Bcomp o d c p m)

/-- Corollary 7.2: the face data exclude the extracted sign measures, for exponents above a
numerical bound and with a numerical constant `Cβ`. -/
theorem GraphJoinPlateauLowCopyFace.exists_sign_measures_eq_zero : ∃ p₀ : ℕ, ∃ Cβ : ℝ, 0 < Cβ ∧
    ∀ {M C₀ outer δ c : ℝ} {q : ℕ} {Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space}
      {p m : Measure (Carrier outer)}, Continuous Bcomp → IsFiniteMeasure p → IsFiniteMeasure m →
      p₀ ≤ q → Odd q → 0 ≤ oscillatorAlpha q → 1 ≤ M → 4 / 3 ≤ C₀ → δ < 1 → 3 / 4 ≤ c →
      (∀ᵐ x ∂(p + m), x.val.2.2.2.2 = 0 ∨ x.val.2.2.2.1 = 1) →
      (∀ᵐ x ∂(p + m), ‖x.val.2.2.1‖ = 1) → (∀ᵐ x ∂(p + m), ‖x.val.2.1‖ ≤ outer) →
      GraphJoinPlateauLowCopyFace M C₀ Cβ q Bcomp outer δ c p m → p = 0 ∧ m = 0 := by
  obtain ⟨p₀, Cβ, hCβ, hpos⟩ := GraphJoinPlateauLowCopyFaceData.exists_position_eq_zero
  refine ⟨p₀, Cβ, hCβ, ?_⟩
  intro M C₀ outer δ c q Bcomp p m hB hp hm hq hodd hα hM hC₀ hδ hc hfaces hdir hball hF
  obtain ⟨D⟩ := hF hp hm hfaces hdir hball
  have hT := measurable_vanishCloseRescale D.symbols hB
  have hz := hpos D hq hodd hα hM hC₀ hδ hc
    ((ae_map_iff hT.aemeasurable ((measurableSet_eq_fun measurable_carrier_l measurable_const).union
      (measurableSet_eq_fun measurable_carrier_u measurable_const))).mpr
        (hfaces.mono fun x hx ↦ vanishCloseRescale_faces D.symbols Bcomp hx))
    ((ae_map_iff hT.aemeasurable (measurableSet_eq_fun
      (continuous_snd.snd.fst.comp continuous_subtypeVal).norm.measurable measurable_const)).mpr
        hdir)
    ((ae_map_iff hT.aemeasurable (measurableSet_le
      (continuous_snd.fst.comp continuous_subtypeVal).norm.measurable measurable_const)).mpr hball)
  have hac := D.signs_ac
  rw [hz, Measure.absolutelyContinuous_zero_iff] at hac
  have hsum := (Measure.map_eq_zero_iff hT.aemeasurable).mp hac
  constructor
  · exact le_antisymm ((Measure.le_add_right le_rfl).trans_eq hsum) (Measure.zero_le _)
  · exact le_antisymm ((Measure.le_add_left le_rfl).trans_eq hsum) (Measure.zero_le _)

end Face

end NLW
