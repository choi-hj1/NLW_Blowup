module

public import NLW.Acoustic.VanishCloseLowActualFiniteTest
public import NLW.Acoustic.VanishCloseLowCopyMass
public import NLW.Acoustic.VanishCloseLowLimitFast

import NLW.Acoustic.VanishCloseLowLimitFace
import all NLW.Scalar.WeylPolynomialTests
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # The two copies as limits of the masses of the signed fields

Step 4 of the proof of Lemma 8.11. The measure of a copy is the projection to the rays of the limit
of the signed field on the fast circle. Its integral of a test of the low window is the integral of
the smooth test of the carrier against the slow limit of the same field.

* `integral_map_fst_vanishCloseLowLimitMeasure`: the statement for one measure.
* `VanishCloseGapFastExtraction.integral_copies`: the two copies.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ContDiff Topology

namespace NLW

local notation "FT" => ℝ × Space
local notation "Ray" => (Fin 11 → ℝ)
local notation "Metric₃" => (WeylPhaseAmbient × Space → Space →L[ℝ] Space)
local notation "Carrier" o => weylPolynomialTestSet (o + 1) (closedBall (0 : Space) 1)

variable {outer N : ℝ} {f : Ray → ℝ}

/-- The projection of the transported limit measure, tested in the low window. -/
theorem integral_map_fst_vanishCloseLowLimitMeasure {ν : Measure (Circle × Carrier outer)}
    {μ : Measure (Carrier outer)} (hν : ν.map Prod.snd = μ) (hdir : ∀ᵐ x ∂μ, ‖x.val.2.2.1‖ = 1)
    (hface : ∀ᵐ x ∂μ, x.val.2.2.2.2 = 0 ∨ x.val.2.2.2.1 = 1)
    (hN : classTwoThreshold ≤ 2 * Real.pi * N) (hf : ContDiff ℝ ∞ f)
    (hfs : tsupport f ⊆ {x | 2 * Real.pi * x 10 < classTwoThreshold}) :
    ∫ x, f x ∂(vanishCloseLowLimitMeasure N ν).map Prod.fst =
      ∫ x : Carrier outer, vanishCloseLowTest f x ∂μ := by
  let e (x : Carrier outer) : Ray := graphJoinRayCoordinates graphJoinCompactMagnitude x.val
  let F := vanishCloseLowLimitFace outer N
  have hF : MeasurableSet F := measurableSet_vanishCloseLowLimitFace N
  have hcm : Measurable fun z : Circle × Carrier outer ↦ f (vanishCloseLowLimitState z).1 :=
    hf.continuous.measurable.comp (measurable_fst.comp measurable_vanishCloseLowLimitState)
  have h₁ : ∫ x, f x ∂(vanishCloseLowLimitMeasure N ν).map Prod.fst =
      ∫ x, f x.1 ∂vanishCloseLowLimitMeasure N ν :=
    integral_map measurable_fst.aemeasurable hf.continuous.aestronglyMeasurable
  have h₂ : ∫ x, f x.1 ∂vanishCloseLowLimitMeasure N ν =
      ∫ z in F, f (vanishCloseLowLimitState z).1 ∂ν :=
    integral_map (f := fun x : Ray × AddCircle (2 * Real.pi) ↦ f x.1)
      measurable_vanishCloseLowLimitState.aemeasurable
        (hf.continuous.measurable.comp measurable_fst).aestronglyMeasurable
  have h₃ : ∫ x : Carrier outer, vanishCloseLowTest f x ∂μ =
      ∫ z, vanishCloseLowTest f z.2.val ∂ν := by
    rw [← hν]
    exact integral_map (f := fun x : Carrier outer ↦ vanishCloseLowTest f x)
      measurable_snd.aemeasurable ((contDiff_vanishCloseLowTest hf).continuous.comp
        continuous_subtypeVal).aestronglyMeasurable
  rw [h₁, h₂, h₃, ← integral_indicator hF]
  refine integral_congr_ae ?_
  have hdir' : ∀ᵐ z ∂ν, ‖z.2.val.2.2.1‖ = 1 := by
    rw [← hν] at hdir
    exact ae_of_ae_map measurable_snd.aemeasurable hdir
  have hface' : ∀ᵐ z ∂ν, z.2.val.2.2.2.2 = 0 ∨ z.2.val.2.2.2.1 = 1 := by
    rw [← hν] at hface
    exact ae_of_ae_map measurable_snd.aemeasurable hface
  filter_upwards [hdir', hface'] with z hz hz'
  have hbox : z.2.val ∈ weylPhaseTorus ×ˢ (closedBall (0 : Space) (outer + 1) ×ˢ
    (closedBall (0 : Space) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))) := z.2.property
  by_cases hu : z.2.val.2.2.2.1 = 1
  · rw [indicator_of_notMem fun h : z ∈ F ↦ h.1.2.ne hu, vanishCloseLowTest_eq_zero f (by rw [hu]; norm_num)]
  · have hu' : z.2.val.2.2.2.1 < 1 := lt_of_le_of_ne hbox.2.2.2.1.2 hu
    have hl : z.2.val.2.2.2.2 = 0 := hz'.resolve_right hu
    rw [vanishCloseLowTest_eq hfs hz hu']
    by_cases hm : graphJoinCompactMagnitude z.2.val ≤ N
    · rw [indicator_of_mem (show z ∈ F from ⟨⟨hl, hu'⟩, hm⟩)]
      rfl
    · rw [indicator_of_notMem fun h : z ∈ F ↦ hm h.2]
      refine (image_eq_zero_of_notMem_tsupport fun h ↦ ?_).symm
      have h₁ : 2 * Real.pi * graphJoinCompactMagnitude z.2.val < classTwoThreshold := hfs h
      have h₂ := mul_lt_mul_of_pos_left (not_le.1 hm) Real.two_pi_pos
      exact absurd (hN.trans_lt h₂) h₁.not_gt

variable {ho : 0 < outer} {B : Metric₃} {phase : ℕ → ℝ → WeylPhaseAmbient} {k : ℕ → ℝ} {δ : ℝ}
  {θ : ℕ → ℝ → Circle} {Yp Ym : ℕ → FT → ℂ} {μ : Fin 4 → Measure (Carrier outer)}

/-- The slow pairings of a fast-angle extraction. -/
theorem VanishCloseGapFastExtraction.tendsto_lowActualSlow {H : ℕ → ℝ → ℝ}
    (F : VanishCloseGapFastExtraction ho B phase H θ Yp Ym μ) (j : Fin 4) {q : WeylTestAmbient → ℝ}
    (hq : ContDiff ℝ ∞ q) :
    Tendsto (vanishCloseLowSlowPairing ho B (fun n ↦ phase (F.τ n)) (fun n ↦ H (F.τ n))
      (fun n ↦ weylLpPolarization (Yp (F.τ n)) (Ym (F.τ n)) j) q) atTop
        (𝓝 (∫ x : Carrier outer, q x ∂μ j)) := by
  have h := F.tendsto_pairing j (fun x ↦ q x.2) (hq.continuous.comp continuous_snd) (fun _ ↦ hq)
    fun k _ ↦ (hq.continuous_iteratedFDeriv (by exact_mod_cast le_top)).comp continuous_snd
  have h₁ : ∫ x : Circle × Carrier outer, q x.2 ∂F.ν j = ∫ x : Carrier outer, q x ∂μ j := by
    rw [← F.map_snd j]
    exact (integral_map measurable_snd.aemeasurable
      (hq.continuous.comp continuous_subtypeVal).aestronglyMeasurable).symm
  rw [← h₁]
  exact h

/-- Step 4 of the proof of Lemma 8.11: the two copies as slow limits of the two signed fields, for
fields which vanish at negative times. -/
theorem VanishCloseGapFastExtraction.integral_copies (hk : ∀ n, 0 < k n) (hk₀ : Tendsto k atTop (𝓝 0))
    (hδ : 0 ≤ δ)
    (F : VanishCloseGapFastExtraction ho B phase (fun n ↦ carrierScale (k n) δ) θ Yp Ym μ)
    (hYp : ∀ n t, t < 0 → ∀ ξ, Yp n (t, ξ) = 0) (hYm : ∀ n t, t < 0 → ∀ ξ, Ym n (t, ξ) = 0)
    (hN : classTwoThreshold ≤ 2 * Real.pi * N) (hf : ContDiff ℝ ∞ f)
    (hfs : tsupport f ⊆ {x | 2 * Real.pi * x 10 < classTwoThreshold}) (s : Bool) :
    ∫ x, f x ∂vanishCloseLowCopies (fun j ↦ vanishCloseLowLimitMeasure N (F.ν j)) s =
      ∫ x : Carrier outer, vanishCloseLowTest f x ∂μ (if s then 0 else 1) := by
  have hfin (j : Fin 4) : IsFiniteMeasure (μ j) := by
    have := F.isFiniteMeasure j
    rw [← F.map_snd j]
    infer_instance
  have hae (j : Fin 4) (hj : ∀ n t, t < 0 → ∀ ξ,
      weylLpPolarization (Yp (F.τ n)) (Ym (F.τ n)) j (t, ξ) = 0) :=
    ae_unit_direction_and_faces_of_forward (ho := ho) (B := B) (phase := fun n ↦ phase (F.τ n))
      (k := fun n ↦ k (F.τ n)) (δ := δ) (fun n ↦ hk _) (hk₀.comp F.strictMono.tendsto_atTop) hδ
      (X := fun n ↦ weylLpPolarization (Yp (F.τ n)) (Ym (F.τ n)) j) hj (μ := μ j)
      fun q hq ↦ F.tendsto_lowActualSlow j hq
  cases s
  · obtain ⟨h₁, h₂⟩ := hae 1 fun n t ht ξ ↦ hYm _ t ht ξ
    exact integral_map_fst_vanishCloseLowLimitMeasure (F.map_snd 1) h₁ h₂ hN hf hfs
  · obtain ⟨h₁, h₂⟩ := hae 0 fun n t ht ξ ↦ hYp _ t ht ξ
    exact integral_map_fst_vanishCloseLowLimitMeasure (F.map_snd 0) h₁ h₂ hN hf hfs

end NLW
