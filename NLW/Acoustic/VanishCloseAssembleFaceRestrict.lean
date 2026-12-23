module

public import NLW.Acoustic.VanishCloseHighFaceCarrier
public import NLW.Acoustic.VanishCloseLowCopyFace
public import NLW.Acoustic.VanishCloseGapExtractionFast
public import NLW.Acoustic.VanishCloseHighFaceReadout

import all NLW.Acoustic.VanishCloseGapExtractionFace
import all NLW.Scalar.WeylPolynomialTests
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Restriction of a current to positive slots

Lemma 8.10: the positive-frequency current is used only above a positive magnitude, and on the face
`k = ∞` nothing is needed when there is no mass there.

* `vanishCloseInfiniteFaceLaws_of_null`: the identities on `k = ∞` for measures without mass there.
* `integral_assembleFace_restrict`: integrals over the finite face of functions which vanish at small magnitudes do not
  see the current at small slots.
* `VanishCloseGapFastExtraction.tendsto_slow`: the slow limits of an extraction.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace NNReal ENNReal Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "Ray" => (Fin 11 → ℝ)
local notation "Carrier" o => weylPolynomialTestSet (o + 1) (closedBall (0 : Space) 1)

variable {outer : ℝ}

/-- Without mass on the face `k = ∞` the identities there are trivial. -/
theorem vanishCloseInfiniteFaceLaws_of_null (L : GraphJoinPlateauLimitSymbols (outer + 1)) (δ c : ℝ)
    {position : Measure (Carrier outer)} {current : Bool → Measure (Carrier outer)}
    (hp : position (graphJoinInfiniteFrequencyFace outer) = 0)
    (hc : ∀ s, current s (graphJoinInfiniteFrequencyFace outer) = 0) :
    Nonempty (VanishCloseInfiniteFaceLaws L δ c position current) := by
  have hr {μ : Measure (Carrier outer)} (h : μ (graphJoinInfiniteFrequencyFace outer) = 0) :
      μ.restrict (graphJoinInfiniteFrequencyFace outer) = 0 := Measure.restrict_eq_zero.mpr h
  have hb {μ : Measure (Carrier outer)} (h : μ (graphJoinInfiniteFrequencyFace outer) = 0)
      (φ : ℝ → ℝ≥0) : vanishCloseBandMeasure outer μ φ = 0 := by
    unfold vanishCloseBandMeasure logFaceRescaledMeasure
    rw [hr h, withDensity_zero_left, Measure.map_zero]
  have hh {μ : Measure (Carrier outer)} (h : μ (graphJoinInfiniteFrequencyFace outer) = 0) :
      vanishCloseHighMeasure outer 1 μ = 0 := by
    rw [vanishCloseHighMeasure, hr h, Measure.map_zero]
  have hz {μ : Measure (Carrier outer)} (h : μ (graphJoinInfiniteFrequencyFace outer) = 0)
      {A : Set (Carrier outer)} (hA : A ⊆ graphJoinInfiniteFrequencyFace outer) : μ A = 0 :=
    measure_mono_null hA h
  refine ⟨⟨1, one_pos, fun f _ ↦ ?_, fun A _ hA ↦ ?_, fun A _ hA ↦ ?_, fun f _ _ _ ↦ ?_,
    fun f _ _ _ ↦ ?_, fun f _ _ _ ↦ ?_⟩⟩
  · rw [hb hp, hb (hc true), hb (hc false)]
    simp only [integral_zero_measure, sub_self, add_zero]
  · have hA' := hA.trans inter_subset_left
    simp only [measureReal_def, hz hp hA', hz (hc true) hA', hz (hc false) hA', ENNReal.toReal_zero,
      sub_self, abs_zero, le_refl]
  · have hA' := hA.trans inter_subset_left
    rw [hz hp hA', hz (hc true) hA', hz (hc false) hA', add_zero]
  · rw [hh hp, hh (hc true), hh (hc false)]
    simp only [integral_zero_measure, sub_self, add_zero]
  · rw [hh (hc true), integral_zero_measure]
  · rw [hh (hc false), integral_zero_measure]

/-- The finite face at slots at least `a₁`. -/
@[expose] def assembleFaceUpper (outer a₁ : ℝ) : Set (Carrier outer) :=
  graphJoinFiniteLogFace outer ∩ {x | a₁ ≤ x.val.2.2.2.1}

theorem measurableSet_assembleFaceUpper (outer a₁ : ℝ) : MeasurableSet (assembleFaceUpper outer a₁) :=
  measurableSet_graphJoinFiniteLogFace.inter (measurableSet_le measurable_const measurable_carrier_u)

/-- A positive magnitude in the frozen metric gives a positive slot. -/
theorem exists_assembleFace_slot (L : GraphJoinPlateauLimitSymbols (outer + 1))
    {Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space} {κ : ℝ} (hκ : 0 < κ)
    (hB : Continuous Bcomp)
    (hell : ∀ q ∈ weylPhaseTorus, ∀ y x, κ * ‖x‖ ^ 2 ≤ inner ℝ x (Bcomp (q, y) x)) {b : ℝ} (hb : 0 < b) :
    ∃ a₁ ∈ Ioo (0 : ℝ) 1, ∀ x ∈ graphJoinFiniteLogFace outer,
      b ≤ vanishCloseFactor L Bcomp x.val * graphJoinCompactMagnitude x.val → a₁ ≤ x.val.2.2.2.1 := by
  obtain ⟨D, hD⟩ := isCompact_univ.exists_bound_of_continuousOn
    (continuous_vanishCloseFactor_carrier L hB hκ hell).continuousOn
  have hD₀ : 0 < |D| + 1 := by positivity
  refine ⟨b / (b + (|D| + 1)), ⟨by positivity, (div_lt_one (by positivity)).mpr (by linarith only [hD₀])⟩,
    fun x hx hbx ↦ ?_⟩
  have hu := vanishCloseGap_carrier_u x
  have hd : 0 < 1 - x.val.2.2.2.1 := sub_pos.mpr hx.2
  have hf : vanishCloseFactor L Bcomp x.val ≤ |D| + 1 :=
    ((le_abs_self _).trans ((hD x (mem_univ _)).trans (le_abs_self D))).trans (by linarith only)
  have h₁ : b ≤ (|D| + 1) * (x.val.2.2.2.1 / (1 - x.val.2.2.2.1)) :=
    hbx.trans (mul_le_mul_of_nonneg_right hf (div_nonneg hu.1 hd.le))
  rw [← mul_div_assoc, le_div_iff₀ hd] at h₁
  rw [div_le_iff₀ (by positivity)]
  linarith only [h₁]

/-- Integrals over the finite face, in the frozen magnitude, of functions which vanish at magnitudes below `b`
are the same for a measure and for its restriction to slots at least `a₁`. -/
theorem integral_assembleFace_restrict (L : GraphJoinPlateauLimitSymbols (outer + 1))
    {Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space} (hB : Continuous Bcomp) {a₁ b : ℝ}
    (ha₁ : ∀ x ∈ graphJoinFiniteLogFace outer,
      b ≤ vanishCloseFactor L Bcomp x.val * graphJoinCompactMagnitude x.val → a₁ ≤ x.val.2.2.2.1)
    (ξ : Measure (Carrier outer)) {G : Ray → ℝ} (hG : ∀ x, x 10 < b → G x = 0) :
    ∫ x, G x ∂vanishCloseFiniteMeasure outer ((ξ.restrict (assembleFaceUpper outer a₁)).map
        (vanishCloseRescale L Bcomp)) (fun _ ↦ 1) =
      ∫ x, G x ∂vanishCloseFiniteMeasure outer (ξ.map (vanishCloseRescale L Bcomp)) fun _ ↦ 1 := by
  let T := vanishCloseRescale L Bcomp
  have hT : Measurable T := measurable_vanishCloseRescale L hB
  let e (x : Carrier outer) : Ray := graphJoinRayCoordinates graphJoinCompactMagnitude x.val
  have he : Measurable e :=
    (measurable_graphJoinRayCoordinates measurable_graphJoinCompactMagnitude).comp measurable_subtypeVal
  let S : Set Ray := {x | b ≤ x 10}
  have hS : MeasurableSet S := measurableSet_le measurable_const (measurable_pi_apply 10)
  have hval (μ : Measure (Carrier outer)) {s : Set Ray} (hs : MeasurableSet s) :
      vanishCloseFiniteMeasure outer (μ.map T) (fun _ ↦ 1) s =
        μ (T ⁻¹' (e ⁻¹' s ∩ graphJoinFiniteLogFace outer)) := by
    unfold vanishCloseFiniteMeasure logFaceRescaledMeasure
    have h₁ : ((μ.map T).restrict (graphJoinFiniteLogFace outer)).withDensity
        (fun _ ↦ ((1 : ℝ≥0) : ℝ≥0∞)) = (μ.map T).restrict (graphJoinFiniteLogFace outer) := by
      rw [ENNReal.coe_one]
      exact withDensity_one
    rw [h₁, Measure.map_apply he hs, Measure.restrict_apply (he hs), Measure.map_apply hT
      ((he hs).inter measurableSet_graphJoinFiniteLogFace)]
  have hrestr : (vanishCloseFiniteMeasure outer ((ξ.restrict (assembleFaceUpper outer a₁)).map T)
      (fun _ ↦ 1)).restrict S = (vanishCloseFiniteMeasure outer (ξ.map T) fun _ ↦ 1).restrict S := by
    refine Measure.ext fun s hs ↦ ?_
    rw [Measure.restrict_apply hs, Measure.restrict_apply hs, hval _ (hs.inter hS),
      hval _ (hs.inter hS), Measure.restrict_apply (hT ((he (hs.inter hS)).inter
        measurableSet_graphJoinFiniteLogFace))]
    congr 1
    refine inter_eq_left.mpr fun x hx ↦ ?_
    have hxf : x ∈ graphJoinFiniteLogFace outer := (vanishCloseGapRescale_mem_finiteLogFace
      (f := fun x : Carrier outer ↦ vanishCloseFactor L Bcomp x.val)
      (fun x ↦ vanishCloseFactor_pos L Bcomp x.val) x).mp hx.2
    refine ⟨hxf, ha₁ x hxf ?_⟩
    have h : b ≤ graphJoinCompactMagnitude (T x).val := hx.1.2
    rwa [graphJoinCompactMagnitude_vanishCloseRescale L Bcomp hxf.2] at h
  have hset (μ : Measure Ray) : ∫ x, G x ∂μ = ∫ x in S, G x ∂μ :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ hG x (not_le.mp hx)).symm
  rw [hset, hset (vanishCloseFiniteMeasure outer (ξ.map T) fun _ ↦ 1), hrestr]

/-- The slow limits of an extraction with the fast angle. -/
theorem VanishCloseGapFastExtraction.tendsto_slow {ho : 0 < outer}
    {B : WeylPhaseAmbient × Space → Space →L[ℝ] Space} {phase : ℕ → ℝ → WeylPhaseAmbient}
    {H : ℕ → ℝ → ℝ} {θ : ℕ → ℝ → Circle} {Z Y : ℕ → ST → ℂ} {μ : Fin 4 → Measure (Carrier outer)}
    (E : VanishCloseGapFastExtraction ho B phase H θ Z Y μ) (j : Fin 4) {q : WeylTestAmbient → ℝ}
    (hq : ContDiff ℝ ∞ q) :
    Tendsto (fun n ↦ evaluatedWeylPairing (volume : Measure ℝ) B
      (graphSourceCutoff ho (lt_add_one outer))
      (fun x ↦ 1 - graphSourceCutoff zero_lt_one one_lt_two x) q (phase (E.τ n)) (H (E.τ n))
      (fun a ↦ max 1 (Real.log (1 / H (E.τ n) a))) (weylLpPolarization (Z (E.τ n)) (Y (E.τ n)) j)) atTop
      (𝓝 (∫ x : Carrier outer, q x ∂μ j)) := by
  have h := E.tendsto_pairing j (fun z ↦ q z.2) (hq.continuous.comp continuous_snd) (fun _ ↦ hq)
    fun k _ ↦ (hq.continuous_iteratedFDeriv (by simp)).comp continuous_snd
  have hc : Continuous fun x : Carrier outer ↦ q x.val := hq.continuous.comp continuous_subtypeVal
  have he : ∫ x : Carrier outer, q x ∂μ j = ∫ x : Circle × Carrier outer, q x.2 ∂E.ν j := by
    rw [← E.map_snd j]
    exact integral_map measurable_snd.aemeasurable hc.aestronglyMeasurable
  rw [he]
  exact h

/-- Two extractions of the same first field have the same position measure. -/
theorem VanishCloseGapFastExtraction.position_eq {ho : 0 < outer}
    {B : WeylPhaseAmbient × Space → Space →L[ℝ] Space} {phase : ℕ → ℝ → WeylPhaseAmbient}
    {H : ℕ → ℝ → ℝ} {θ : ℕ → ℝ → Circle} {Z Y : ℕ → ST → ℂ} {μ : Fin 4 → Measure (Carrier outer)}
    (E : VanishCloseGapFastExtraction ho B phase H θ Z Y μ) {μ₀ : Measure (Carrier outer)}
    [IsFiniteMeasure μ₀]
    (h : ∀ {q : WeylTestAmbient → ℝ}, ContDiff ℝ ∞ q →
      Tendsto (fun n ↦ evaluatedWeylPairing (volume : Measure ℝ) B
        (graphSourceCutoff ho (lt_add_one outer))
        (fun x ↦ 1 - graphSourceCutoff zero_lt_one one_lt_two x) q (phase n) (H n)
        (fun a ↦ max 1 (Real.log (1 / H n a))) (Z n)) atTop (𝓝 (∫ x : Carrier outer, q x ∂μ₀))) :
    μ 0 = μ₀ := by
  have := E.isFiniteMeasure 0
  have : IsFiniteMeasure (μ 0) := by
    rw [← E.map_snd 0]
    exact Measure.isFiniteMeasure_map _ _
  exact measure_eq_of_smooth_carrier_tests fun q hq ↦ tendsto_nhds_unique (E.tendsto_slow 0 hq)
    ((h hq).comp E.strictMono.tendsto_atTop)

end NLW
