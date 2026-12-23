module

public import NLW.Acoustic.VanishCloseHighFaceData
public import NLW.Acoustic.VanishCloseLowLimitFace
public import NLW.Acoustic.VanishCloseReadoutMagnitude

import all NLW.Acoustic.VanishCloseGapExtractionFace
import all NLW.Scalar.WeylPolynomialTests
import Mathlib.Tactic.Linarith

/-! # The face data from its parts

Corollary 7.2 and the proof of Proposition 8.1. The fields of `GraphJoinPlateauHighFaceData` come
from five sources: the geometry of the controlled paths, the fast-angle limits of the low system,
the identities on the face `k = ∞`, the identity (8.24) with the windows of (2.20), and the
transport identity (8.13) at positive magnitudes. This module states the first two sources as
predicates and assembles the data.

* `VanishCloseAssembleGeometry`: the path geometry for symbols on the closed ball.
* `VanishCloseAssembleLow`: the low limits, with equality of the two currents on the overlap.
* `exists_assembleFace_core`: the assembly.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace Topology NNReal ENNReal

namespace NLW

local notation "Ray" => (Fin 11 → ℝ)
local notation "RayR" => ResolvedRayPhase Space
local notation "Carrier" o => weylPolynomialTestSet (o + 1) (closedBall (0 : Space) 1)

section Predicates

variable {outer : ℝ}

/-- Proposition 7.1, Lemma 7.5 and (7.5), for the limiting symbols on the closed ball of radius
`outer`: class (i) for magnitude ratios at most `M` and for a fixed sign above `M`, the growth along
null lines, and for all top magnitudes `N ≤ 2` a set of states which contains the complete class
(ii) paths, with its orientation and weighted geometry. These are the geometric fields of
`GraphJoinPlateauHighFaceData`. -/
structure VanishCloseAssembleGeometry (M C₀ Cβ : ℝ) (q : ℕ)
    (L : GraphJoinPlateauLimitSymbols (outer + 1)) (δ : ℝ) : Prop where
  rate_ne_zero : L.Ω.1 ≠ 0
  paths : ∀ lo hi, 0 < lo → lo ≤ hi → hi ≤ M * lo →
    vanishCloseControlledBoxGeometry (L.mono (le_add_of_nonneg_right zero_le_one) :
      GraphJoinPlateauLimitSymbols outer) δ C₀ lo hi
  high_paths : vanishCloseClassOneGeometry (L.mono (le_add_of_nonneg_right zero_le_one) :
    GraphJoinPlateauLimitSymbols outer) δ 1 M
  null_growth : ∃ C, vanishCloseNullLineGrowth
    (L.mono (le_add_of_nonneg_right zero_le_one) : GraphJoinPlateauLimitSymbols outer) δ C
  class_two : ∀ N ≤ 2, ∀ c, 3 / 4 ≤ c → ∃ states : Set RayR,
    states ⊆ vanishCloseLowStates (L.mono (le_add_of_nonneg_right zero_le_one) :
      GraphJoinPlateauLimitSymbols outer) N ∧
    vanishCloseLowConfined (L.mono (le_add_of_nonneg_right zero_le_one) :
      GraphJoinPlateauLimitSymbols outer) N δ c C₀ (Real.sqrt (1 + 2 * oscillatorAlpha q))
        (4 * (Cβ * oscillatorAlpha q)) states ∧
    ∃ o : ResolvedRayOrientation states (resolvedRayVelocity L.k L.mom L.Ω δ) C₀,
      Nonempty (ResolvedRayWeightedGeometry o (Real.sqrt (1 + 2 * oscillatorAlpha q)))

/-- (8.17), Lemma 8.11: the fast-angle limits of the low system for the position measure, and
equality of the current of the two low copies with the positive-frequency current for magnitudes
between `b` and the threshold `k_-`. These are the inputs of
`exists_vanishCloseLowFast_joined_law_carrier`. -/
@[expose] def VanishCloseAssembleLow (L : GraphJoinPlateauLimitSymbols (outer + 1)) (q : ℕ) {P g : ℝ → ℝ}
    (hP : Continuous P) (hg : Continuous g) (δ c N b : ℝ) (position : Measure (Carrier outer))
    (current : Bool → Measure (Carrier outer)) : Prop :=
  ∃ F : VanishCloseLowFast (L.mono (le_add_of_nonneg_right zero_le_one) :
      GraphJoinPlateauLimitSymbols outer) q hP hg δ c N (vanishCloseFiniteMeasure outer position fun _ ↦ 1),
    ∀ f : Ray → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      tsupport f ⊆ {x | b < x 10 ∧ 2 * Real.pi * x 10 < classTwoThreshold} →
      (∫ x, f x ∂vanishCloseFiniteMeasure outer (current true) fun _ ↦ 1) -
          ∫ x, f x ∂vanishCloseFiniteMeasure outer (current false) (fun _ ↦ 1) =
        (∫ x, f x ∂vanishCloseLowCopies F.η true) - ∫ x, f x ∂vanishCloseLowCopies F.η false

end Predicates

/-- A set of the carrier splits into its parts on the two faces, up to a null set. -/
private theorem real_split {outer : ℝ} {μ : Measure (Carrier outer)} [IsFiniteMeasure μ]
    (hμ : ∀ᵐ x ∂μ, x.val.2.2.2.2 = 0 ∨ x.val.2.2.2.1 = 1) {A : Set (Carrier outer)}
    (hA : MeasurableSet A) : μ.real A = μ.real (A ∩ graphJoinFiniteLogFace outer) +
      μ.real (A ∩ graphJoinInfiniteFrequencyFace outer) := by
  have hd : Disjoint (A ∩ graphJoinFiniteLogFace outer) (A ∩ graphJoinInfiniteFrequencyFace outer) :=
    disjoint_left.mpr fun x hx hy ↦ hx.2.2.ne hy.2
  have hu : (A : Set (Carrier outer)) =ᵐ[μ] (A ∩ graphJoinFiniteLogFace outer ∪
      A ∩ graphJoinInfiniteFrequencyFace outer : Set (Carrier outer)) := by
    filter_upwards [hμ] with x hx
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · by_cases hu : x.val.2.2.2.1 = 1
      · exact .inr ⟨h, hu⟩
      · exact .inl ⟨h, hx.resolve_right hu, lt_of_le_of_ne (vanishCloseGap_carrier_u x).2 hu⟩
    · rcases h with h | h
      · exact h.1
      · exact h.1
  rw [measureReal_congr hu, measureReal_union hd (hA.inter measurableSet_graphJoinInfiniteFrequencyFace)]

/-- Corollary 7.2 and the proof of Proposition 8.1: the face data from its parts, for exponents
above a numerical bound. The measures `position` and `current` are given in the comparison metric.
Assumed are:

* the path geometry `hgeo`;
* the windows `n`, `w` of (2.20) and the absence of mass on them;
* domination of the current for `k ≥ k_-` on the finite face and on the face `k = ∞`;
* the identities `hinf` on the face `k = ∞`;
* the low limits `hlow`, and (8.13) above a magnitude `b < k_- / (2 π)`. -/
theorem exists_assembleFace_core : ∃ p₀ : ℕ, ∀ {q : ℕ} {P g : ℝ → ℝ}, p₀ ≤ q → Odd q →
    (hP : ∀ θ, HasDerivAt P (g θ) θ) → (hg : ∀ θ, HasDerivAt g (-(P θ ^ q)) θ) → 0 < P 0 →
    Function.Even P → Function.Antiperiodic P Real.pi →
    ∀ {outer δ c M C₀ Cβ b : ℝ} (L : GraphJoinPlateauLimitSymbols (outer + 1))
      {Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space}, Continuous Bcomp → 3 / 4 ≤ c →
      VanishCloseAssembleGeometry M C₀ Cβ q L δ →
      ∀ {p m position : Measure (Carrier outer)} {current : Bool → Measure (Carrier outer)}
        [IsFiniteMeasure p] [IsFiniteMeasure m] [IsFiniteMeasure position]
        [∀ s, IsFiniteMeasure (current s)],
      (∀ᵐ x ∂(p + m), x.val.2.2.2.2 = 0 ∨ x.val.2.2.2.1 = 1) →
      (∀ᵐ x ∂(p + m), ‖x.val.2.2.1‖ = 1) → (∀ᵐ x ∂(p + m), ‖x.val.2.1‖ ≤ outer) →
      position ≪ p + m → (∀ s, current s ≪ p + m) → p + m ≪ position →
      (∀ A, MeasurableSet A → (∀ x ∈ A, x ∈ graphJoinFiniteLogFace outer ∧
          classTwoThreshold ≤ 2 * Real.pi * vanishCloseFrozenMagnitude L Bcomp x.val) →
        |(current true).real A - (current false).real A| ≤ C₀ * position.real A) →
      (∀ A, MeasurableSet A → A ⊆ graphJoinInfiniteFrequencyFace outer →
        |(current true).real A - (current false).real A| ≤ C₀ * position.real A) →
      VanishCloseInfiniteFaceLaws L δ c (position.map (vanishCloseRescale L Bcomp))
        (fun s ↦ (current s).map (vanishCloseRescale L Bcomp)) →
      ∀ {n w : ℕ → ℝ}, (∀ j, 0 < w j) → (∀ j, classTwoThreshold ≤ 2 * Real.pi * (n j - w j)) →
        2 * Real.pi * n 0 ≤ 2 → Monotone n → (∀ t, ∃ j, t < n j) →
        (∀ j, n (j + 1) + w (j + 1) ≤ M * (n j - w j)) →
        (∀ j, ∀ᵐ x ∂((p + m).map (vanishCloseRescale L Bcomp)), x ∈ graphJoinFiniteLogFace outer →
          2 * w j ≤ |graphJoinCompactMagnitude x.val - n j|) →
      2 * Real.pi * b < classTwoThreshold →
      VanishCloseAssembleLow L q (continuous_iff_continuousAt.mpr fun θ ↦ (hP θ).continuousAt)
        (continuous_iff_continuousAt.mpr fun θ ↦ (hg θ).continuousAt) δ c (n 0) b
        (position.map (vanishCloseRescale L Bcomp))
        (fun s ↦ (current s).map (vanishCloseRescale L Bcomp)) →
      vanishCloseWindowSignedLawAbove b (L.field δ c)
        (vanishCloseFiniteMeasure outer (position.map (vanishCloseRescale L Bcomp)) fun _ ↦ 1)
        (vanishCloseFiniteMeasure outer ((current true).map (vanishCloseRescale L Bcomp)) fun _ ↦ 1)
        (vanishCloseFiniteMeasure outer ((current false).map (vanishCloseRescale L Bcomp)) fun _ ↦ 1) →
      Nonempty (GraphJoinPlateauHighFaceData M C₀ Cβ q Bcomp outer δ c p m) := by
  obtain ⟨p₀, hjoin⟩ := exists_vanishCloseLowFast_joined_law_carrier
  refine ⟨p₀, ?_⟩
  intro q P g hq hodd hP hg h₀ heven hanti outer δ c M C₀ Cβ b L Bcomp hB hc hgeo p m position current
    _ _ _ _ hfaces hdir hball hpos hcur hsig hdomF hdomI hinf n w hw hthr hn₀ hmono hunb hratio hgap hb
    hlow hlaw
  let T := vanishCloseRescale L Bcomp
  have hT : Measurable T := measurable_vanishCloseRescale L hB
  have hac {μ ν : Measure (Carrier outer)} (h : μ ≪ ν) : μ.map T ≪ ν.map T := h.map hT
  have hposf : IsFiniteMeasure (position.map T) := Measure.isFiniteMeasure_map _ _
  have hcurf (s : Bool) : IsFiniteMeasure ((current s).map T) := Measure.isFiniteMeasure_map _ _
  have hdir' : ∀ᵐ x ∂((p + m).map T), ‖x.val.2.2.1‖ = 1 := (ae_map_iff hT.aemeasurable
    (measurableSet_eq_fun (continuous_snd.snd.fst.comp continuous_subtypeVal).norm.measurable
      measurable_const)).mpr hdir
  have hball' : ∀ᵐ x ∂((p + m).map T), ‖x.val.2.1‖ ≤ outer := (ae_map_iff hT.aemeasurable
    (measurableSet_le (continuous_snd.fst.comp continuous_subtypeVal).norm.measurable
      measurable_const)).mpr hball
  obtain ⟨F, hover⟩ := hlow
  obtain ⟨states, hsub, hconf, o, ho⟩ := hgeo.class_two (2 * Real.pi * n 0) hn₀ c hc
  have hdom : ∀ A : Set (Carrier outer), MeasurableSet A →
      (∀ x ∈ A, x ∈ graphJoinFiniteLogFace outer →
        classTwoThreshold ≤ 2 * Real.pi * graphJoinCompactMagnitude x.val) →
      |((current true).map T).real A - ((current false).map T).real A| ≤
        C₀ * (position.map T).real A := by
    intro A hA hAs
    let A' := T ⁻¹' A
    have hA' : MeasurableSet A' := hT hA
    have hreal (μ : Measure (Carrier outer)) : (μ.map T).real A = μ.real A' := by
      rw [measureReal_def, Measure.map_apply hT hA, measureReal_def]
    rw [hreal, hreal, hreal, real_split (hfaces.filter_mono (hcur true).ae_le) hA',
      real_split (hfaces.filter_mono (hcur false).ae_le) hA',
      real_split (hfaces.filter_mono hpos.ae_le) hA']
    have h₁ := hdomF (A' ∩ graphJoinFiniteLogFace outer)
      (hA'.inter measurableSet_graphJoinFiniteLogFace) fun x hx ↦ by
        refine ⟨hx.2, ?_⟩
        have hTx : T x ∈ graphJoinFiniteLogFace outer := (vanishCloseGapRescale_mem_finiteLogFace
          (f := fun x : Carrier outer ↦ vanishCloseFactor L Bcomp x.val)
          (fun x ↦ vanishCloseFactor_pos L Bcomp x.val) x).mpr hx.2
        have h := hAs (T x) hx.1 hTx
        rwa [graphJoinCompactMagnitude_vanishCloseRescale L Bcomp hx.2.2] at h
    have h₂ := hdomI (A' ∩ graphJoinInfiniteFrequencyFace outer)
      (hA'.inter measurableSet_graphJoinInfiniteFrequencyFace) inter_subset_right
    rw [abs_le] at h₁ h₂ ⊢
    constructor <;> linarith only [h₁.1, h₁.2, h₂.1, h₂.2]
  exact ⟨{
    symbols := L
    rate_ne_zero := hgeo.rate_ne_zero
    position := position.map T
    current := fun s ↦ (current s).map T
    finite_position := hposf
    finite_current := hcurf
    position_ac := hac hpos
    current_ac := fun s ↦ hac (hcur s)
    signs_ac := hac hsig
    domination := hdom
    infinite := hinf
    n := n
    w := w
    width_pos := hw
    threshold_le := hthr
    monotone_center := hmono
    unbounded_center := hunb
    window_ratio := hratio
    gap := hgap
    P := P
    g := g
    hasDerivAt_P := hP
    hasDerivAt_g := hg
    pos_P := h₀
    even_P := heven
    antiperiodic_P := hanti
    low := F
    joined_law := hjoin hq hodd hP hg h₀ heven hanti hposf hcurf hdir' hball' (hac hpos)
      (fun s ↦ hac (hcur s)) F hb hover hlaw
    paths := hgeo.paths
    high_paths := hgeo.high_paths
    null_growth := hgeo.null_growth
    states := states
    states_subset := hsub
    confined := hconf
    orientation := o
    geometry := ho.some }⟩

end NLW
