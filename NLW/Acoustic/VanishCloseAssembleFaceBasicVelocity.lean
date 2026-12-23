module

public import NLW.Acoustic.VanishCloseAssembleFaceBasic

import all NLW.Acoustic.GraphJoinRealizedLarge
import all NLW.Acoustic.VanishCloseGapExtractionFace
import all NLW.Acoustic.VanishCloseGapExtractionFailure
import all NLW.Scalar.AdjointCoercivity
import all NLW.Scalar.WeylPolynomialTests
import NLW.Acoustic.GraphBasicSignedExtraction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The velocity measure of the basic sequence

Lemmas 8.9 and 8.10. The velocity of the basic extraction is cut off at `H ⟨ξ⟩ ≈ 1`, so its measure
has no mass at small slots, and at the other slots of the finite face the covariance of the pair
with a lower cutoff gives absolute continuity with respect to the position measure.

* `exists_assembleFace_basic_slots`: no velocity mass at small slots.
* `assembleFace_basic_signs_ac`: absolute continuity of the sign measures.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ComplexOrder ContDiff InnerProductSpace NNReal ENNReal SchwartzMap Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "CT" => ScalarCoordinates 3
local notation "MST" => (Measure.prod (volume : Measure ℝ) (volume : Measure Space))
local notation "Carrier" o => weylPolynomialTestSet (o + 1) (closedBall (0 : Space) 1)

variable {outer : ℝ} {ho : 0 < outer} {Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space} {κ δ : ℝ}
  {rate : ℝ × ℝ} {L₁ L₂ : ℝ} {h : ℕ → ℝ} {v : ℕ → CT → ℂ} {D : ℕ → Fin 3 → CT → ℝ}

/-- The velocity measure of the basic extraction has no mass at small slots. -/
theorem exists_assembleFace_basic_slots (hκ : 0 < κ) (hB : ContDiff ℝ ∞ Bcomp)
    (hEll : ∀ p ∈ weylPhaseTorus, ∀ y x, κ * ‖x‖ ^ 2 ≤ inner ℝ x (Bcomp (p, y) x)) (hδ : 0 ≤ δ)
    (hh : ∀ n, h n ∈ Ioc (0 : ℝ) 1) (hh₀ : Tendsto h atTop (𝓝 0))
    (hv : ∀ n, IsAdjointTest (graphJoinTestBall outer) (v n)) (hD : ∀ n i, ContDiff ℝ ∞ (D n i))
    (hsat : ∃ M, ∀ n, lpNorm (fun z : ST ↦ carrierR (carrierScale (h n) δ z.1)
      (adjointAngularFrequency z.2) • scalarSpatialFourier (scalarTransport (D n) (v n)) z) 2 MST ≤ M)
    {σ : ℕ → ℕ} (hσ : StrictMono σ) {μ₁ : Measure (Carrier outer)} [IsFiniteMeasure μ₁]
    (hpair : ∀ {f : WeylTestAmbient → ℝ}, ContDiff ℝ ∞ f →
      Tendsto (fun n ↦ evaluatedWeylPairing (volume : Measure ℝ) Bcomp
        (graphSourceCutoff ho (lt_add_one outer))
        (fun x ↦ 1 - graphSourceCutoff zero_lt_one one_lt_two x) f
        (graphJoinLargeRebasedPhase rate L₁ L₂ 0) (carrierScale (h (σ n)) δ)
        (fun a ↦ max 1 (Real.log (1 / carrierScale (h (σ n)) δ a)))
        (fun z : ST ↦ carrierP (fun t ↦ Real.smoothTransition (t - 1)) (carrierScale (h (σ n)) δ z.1) z.2 •
          scalarSpatialFourier (scalarTransport (D (σ n)) (v (σ n))) z)) atTop
        (𝓝 (∫ x : Carrier outer, f x ∂μ₁))) :
    ∃ a₁ ∈ Ioo (0 : ℝ) 1, μ₁ {x : Carrier outer | x.val.2.2.2.1 < a₁} = 0 := by
  obtain ⟨χ₀, hχ₀⟩ := exists_vanishCloseGap_plateau ho
  obtain ⟨M, hM⟩ := hsat
  obtain ⟨hm, hfree, -⟩ := vanishClosePositive_transport_tightness (outer := outer) hδ one_pos le_rfl
    (fun n ↦ hh (σ n)) (hh₀.comp hσ.tendsto_atTop) (fun n ↦ hv (σ n)) (fun n ↦ hD (σ n)) χ₀ hχ₀
    ⟨M, fun n ↦ hM (σ n)⟩
  have he (n : ℕ) : vanishClosePositiveTransport 1 (carrierScale (h (σ n)) δ) (D (σ n)) (v (σ n)) =
      fun z : ST ↦ carrierP (fun t ↦ Real.smoothTransition (t - 1)) (carrierScale (h (σ n)) δ z.1) z.2 •
        scalarSpatialFourier (scalarTransport (D (σ n)) (v (σ n))) z := by
    funext z
    rw [vanishClosePositiveTransport, div_one]
  simp only [he] at hm hfree
  let s := √(min 1 κ) * 1 / 2
  have hs : 0 < s := by
    have : 0 < min 1 κ := lt_min one_pos hκ
    positivity
  let a₁ := s / (2 * (1 + s))
  have ha₁ : 0 < a₁ := by positivity
  have ha₂ : a₁ < 1 := by
    rw [div_lt_one (by positivity)]
    linarith only [hs]
  refine ⟨a₁, ⟨ha₁, ha₂⟩, ?_⟩
  refine assembleFace_measure_slots_eq_zero (ho := ho) hκ one_pos hB hEll
    (phase := fun _ ↦ graphJoinLargeRebasedPhase rate L₁ L₂ 0) (fun _ ↦ ?_)
    (fun _ t ↦ graph_join_large_rebased_phase_mem rate L₁ L₂ _ t)
    (H := fun n ↦ carrierScale (h (σ n)) δ)
    (N := fun n b ↦ max 1 (Real.log (1 / carrierScale (h (σ n)) δ b)))
    (fun n ↦ (scale_continuous _ δ).measurable) (fun n t ↦ (scale_pos (hh _).1 δ t).le)
    (fun n ↦ measurable_const.max ((measurable_const.div (scale_continuous _ δ).measurable).log))
    (fun n t ↦ zero_lt_one.trans_le (le_max_left _ _)) (h := fun n ↦ h (σ n))
    (hh₀.comp hσ.tendsto_atTop)
    (fun n t ht ↦ (carrierScale_mem_Icc (hh _).1.le hδ ht.le).2) hm hfree (fun n x hx ↦ ?_) (μ := μ₁)
    hpair ha₂ ?_
  · apply Continuous.measurable
    unfold graphJoinLargeRebasedPhase
    fun_prop
  · constructor
    · by_contra ht
      exact hx (graph_join_basic_signed_fields_zero_before (hv (σ n)) (hD (σ n))
        (carrierScale (h (σ n)) δ) (not_lt.mp ht) x.2).2
    · have hP := left_ne_zero_of_smul hx
      by_contra h₁
      refine hP ?_
      rw [carrierP]
      exact Real.smoothTransition.zero_of_nonpos (by linarith only [not_le.mp h₁])
  · have h₁ : 1 - a₁ = (2 + s) / (2 * (1 + s)) := by
      simp only [a₁]
      field_simp
      ring
    rw [h₁]
    simp only [a₁]
    rw [div_div_div_cancel_right₀ (by positivity), div_lt_iff₀ (by positivity)]
    change s < s * (2 + s)
    exact lt_mul_of_one_lt_right hs (by linarith only [hs])

/-- The sign measures of the basic extraction are absolutely continuous with respect to its position
measure, when there is no mass on the face `k = ∞`. The covariance is that of the pair with a small
cutoff level, at the slot `a₁ / 2` where the velocity mass starts. -/
theorem assembleFace_basic_signs_ac (hκ : 0 < κ) (hB : ContDiff ℝ ∞ Bcomp)
    (hEll : ∀ p ∈ weylPhaseTorus, ∀ y x, κ * ‖x‖ ^ 2 ≤ inner ℝ x (Bcomp (p, y) x))
    (L : GraphJoinPlateauLimitSymbols (outer + 1)) {V : C(ℝ, ℝ)} (hV : Periodic V (2 * Real.pi))
    {phase : ℕ → ℝ → WeylPhaseAmbient} {H : ℕ → ℝ → ℝ} {θ : ℕ → ℝ → Circle} {Z Y : ℕ → ST → ℂ}
    {μ' : Fin 4 → Measure (Carrier outer)}
    (E : VanishCloseGapFastExtraction ho Bcomp phase H θ Z Y μ') {a₁ : ℝ} (ha₁ : 0 < a₁)
    (hcov : VanishClosePositiveSlotCovariance V ho Bcomp phase H θ Z Y
      (vanishCloseGapFrequencyRatio L Bcomp) (vanishCloseGapMetricRatio L) (a₁ / 2))
    {μ₁ : Measure (Carrier outer)} (hslot : μ₁ {x : Carrier outer | x.val.2.2.2.1 < a₁} = 0)
    (hle : μ₁ ≤ μ' 1) (hinf : μ₁ (graphJoinInfiniteFrequencyFace outer) = 0)
    (hface : ∀ᵐ x ∂μ₁, x.val.2.2.2.2 = 0 ∨ x.val.2.2.2.1 = 1) : μ₁ ≪ μ' 0 := by
  have hf : Continuous (vanishCloseGapFrequencyRatio L Bcomp) :=
    continuous_const.mul (continuous_vanishCloseFactor_carrier L hB.continuous hκ hEll)
  refine Measure.AbsolutelyContinuous.mk fun A hA hA₀ ↦ ?_
  have hu : Measurable fun x : Carrier outer ↦ x.val.2.2.2.1 := measurable_carrier_u
  let A₂ := A ∩ (graphJoinFiniteLogFace outer ∩ {x | a₁ ≤ x.val.2.2.2.1})
  have h₂ : μ' 1 A₂ = 0 := E.assembleFace_velocity_ac hV hf
    (vanishCloseGapFrequencyRatio_pos L (Bcomp := Bcomp)) (fun _ ↦ rfl)
    ⟨vanishCloseGapMetricRatio L, continuous_vanishCloseGapMetricRatio L⟩
    (vanishCloseGapMetricRatio_pos L) (vanishCloseGapMetricRatio_rescale L _) ha₁ hcov
    (hA.inter (measurableSet_graphJoinFiniteLogFace.inter (measurableSet_le measurable_const hu)))
    inter_subset_right (measure_mono_null inter_subset_left hA₀)
  have h₂' : μ₁ A₂ = 0 := le_antisymm ((hle A₂).trans h₂.le) zero_le
  have h₃ : μ₁ {x : Carrier outer | ¬(x.val.2.2.2.2 = 0 ∨ x.val.2.2.2.1 = 1)} = 0 := hface
  refine measure_mono_null (fun x hx ↦ ?_) (measure_union_null (measure_union_null hinf h₂')
    (measure_union_null hslot h₃))
  by_cases hu₁ : x.val.2.2.2.1 = 1
  · exact .inl (.inl hu₁)
  by_cases hl : x.val.2.2.2.2 = 0
  · by_cases hx₁ : a₁ ≤ x.val.2.2.2.1
    · exact .inl (.inr ⟨hx, ⟨hl, lt_of_le_of_ne (vanishCloseGap_carrier_u x).2 hu₁⟩, hx₁⟩)
    · exact .inr (.inl (not_le.mp hx₁))
  · exact .inr (.inr (not_or.mpr ⟨hl, hu₁⟩))

end NLW
