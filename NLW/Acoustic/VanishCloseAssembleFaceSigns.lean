module

public import NLW.Acoustic.VanishCloseAssembleFaceSlots
public import NLW.Acoustic.VanishCloseAssembleFaceVelocity
public import NLW.Acoustic.VanishCloseGapExtractionFailure
public import NLW.Acoustic.VanishCloseHighFaceLimits

import all NLW.Acoustic.GraphJoinRealizedLarge
import all NLW.Acoustic.GraphJoinRealizedSigned
import all NLW.Acoustic.VanishCloseGapExtractionFace
import all NLW.Acoustic.VanishCloseGapExtractionFailure
import all NLW.Acoustic.VanishCloseSymbolsSupport
import all NLW.Scalar.AdjointCoercivity
import all NLW.Scalar.WeylPolynomialTests
import NLW.Acoustic.VanishCloseFixedRowsLinear
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The sign measures of the failure sequence and its position measure

Lemma 8.10: both fields of the failure sequence carry the cutoff in `H Λ`, so there is no velocity
mass at small slots. With the covariance at all positive slots and the equality of the two diagonal
measures on the face `k = ∞`, the sign measures are absolutely continuous with respect to the
position measure.

* `GraphJoinFailureSequence.exists_assembleFace_velocity_slots`: no velocity mass at small slots.
* `GraphJoinFailureSequence.assembleFace_signs_ac`: absolute continuity of the sign measures.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ComplexOrder ContDiff InnerProductSpace NNReal SchwartzMap Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "Carrier" o => weylPolynomialTestSet (o + 1) (closedBall (0 : Space) 1)

namespace GraphJoinFailureSequence

variable {δ h₀ c₀ c₁ a outer : ℝ} {ho : 0 < outer} {rate : ℝ × ℝ} {L₁ L₂ : ℝ}
  {Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space}
  {F : ℝ → AdjointProfiles 3 (2 * Real.pi)}
  {g : ℝ → ℝ → ℝ → Fin 3 → Fin 3 → Space → ℝ}
  (S : GraphJoinFailureSequence δ h₀ c₀ c₁ a outer ho rate L₁ L₂ Bcomp F g)

/-- The velocity measure of the failure sequence has no mass at small slots, because of the cutoff at
`H Λ ≥ 1`. -/
theorem exists_assembleFace_velocity_slots (hδ : 0 < δ) (hc₀ : 0 ≤ c₀) {κ : ℝ} (hκ : 0 < κ)
    (hB : ContDiff ℝ ∞ Bcomp)
    (hEll : ∀ p ∈ weylPhaseTorus, ∀ y x, κ * ‖x‖ ^ 2 ≤ inner ℝ x (Bcomp (p, y) x))
    {J : ℝ} (hF : ∀ h ∈ Ioo (0 : ℝ) h₀, (F h).EnergyBounds δ 0 1 J) :
    ∃ a₁ ∈ Ioo (0 : ℝ) 1, S.μ 1 {x : Carrier outer | x.val.2.2.2.1 < a₁} = 0 := by
  have hμ := S.isFiniteMeasure 1
  have hπ := Real.two_pi_pos
  obtain ⟨ε, hε, τ, hτ, hεb, hR⟩ := S.exists_subseq_bracket_lower hδ hc₀ hF
  let ι (n : ℕ) : ℕ := S.σ (τ n)
  have hι : Tendsto ι atTop atTop := S.strictMono.tendsto_atTop.comp hτ
  obtain ⟨χ₀, hχ₀⟩ := exists_vanishCloseGap_plateau ho
  obtain ⟨hm, -, hfree, -⟩ := graph_join_realized_signed_bracket_pair hδ hc₀ (fun n ↦ F (S.h (ι n)))
    (fun n ↦ hF _ (S.mem _).1) S.cStar_mem (fun n ↦ S.k_pos (ι n)) (S.tendsto_k.comp hι)
    (fun n ↦ S.v_isAdjointTest (ι n)) (fun n ↦ (S.mem (ι n)).2.2.2) hR (S.tendsto_l2.comp hι)
    (S.tendsto_low.comp hι) hε hεb χ₀ hχ₀
  let c := 1 / (2 * Real.pi)
  have hc : 0 < c := by positivity
  let s := √(min 1 κ) * c / 2
  have hs : 0 < s := by
    have : 0 < min 1 κ := lt_min one_pos hκ
    positivity
  let a₁ := s / (2 * (1 + s))
  have ha₁ : 0 < a₁ := by positivity
  have ha₂ : a₁ < 1 := by
    rw [div_lt_one (by positivity)]
    linarith only [hs]
  refine ⟨a₁, ⟨ha₁, ha₂⟩, ?_⟩
  refine assembleFace_measure_slots_eq_zero (ho := ho) hκ hc hB hEll
    (phase := fun n ↦ graphJoinLargeRebasedPhase rate L₁ L₂ (S.s (ι n))) (fun n ↦ ?_)
    (fun n t ↦ graph_join_large_rebased_phase_mem rate L₁ L₂ _ t)
    (H := fun n ↦ carrierScale (S.k (ι n)) δ)
    (N := fun n b ↦ max 1 (Real.log (1 / carrierScale (S.k (ι n)) δ b)))
    (fun n ↦ (scale_continuous _ δ).measurable) (fun n t ↦ (scale_pos (S.k_pos _) δ t).le)
    (fun n ↦ measurable_const.max ((measurable_const.div (scale_continuous _ δ).measurable).log))
    (fun n t ↦ zero_lt_one.trans_le (le_max_left _ _)) (h := fun n ↦ S.k (ι n)) (S.tendsto_k.comp hι)
    (fun n t ht ↦ (carrierScale_mem_Icc (S.k_pos _).le hδ.le ht.le).2)
    (Y := fun n ↦ (graphJoinSignedBracketPair (F (S.h (ι n))) δ (S.k (ι n)) (S.v (ι n))).2)
    (fun n ↦ (hm n).2) hfree (fun n x hx ↦ ?_) (μ := S.μ 1)
    (fun hf ↦ (S.tendsto_pairing_velocity hf).comp hτ) ha₂ ?_
  · apply Continuous.measurable
    unfold graphJoinLargeRebasedPhase
    fun_prop
  · have hv := S.v_isAdjointTest (ι n)
    have hx' : graphJoinSignedCutoff (carrierScale (S.k (ι n)) δ x.1) x.2 •
      scalarSpatialFourier (scalarTransport ((F (S.h (ι n))).B δ 0 1 (S.k (ι n)) 0) (S.v (ι n))) x ≠ 0 :=
        hx
    constructor
    · by_contra ht
      refine hx' ?_
      have hD : IsAdjointTest (graphJoinTestBall outer)
          (scalarTransport ((F (S.h (ι n))).B δ 0 1 (S.k (ι n)) 0) (S.v (ι n))) := by
        have h := isTest_transport ((hF _ (S.mem (ι n)).1).smooth_drift (S.k (ι n)) (S.k_pos _) 0)
          (show IsTest (S.v (ι n)) from ⟨hv.1, hv.2.1⟩)
        exact ⟨h.1, h.2, fun x hx ↦ hv.2.2 x (tsupport_scalarTransport_subset _ _ hx)⟩
      rw [graph_join_signed_fourier_zero hD (not_lt.mp ht), smul_zero]
    · have hχ : graphJoinSignedCutoff (carrierScale (S.k (ι n)) δ x.1) x.2 ≠ 0 := left_ne_zero_of_smul hx'
      have h₁ : 1 < carrierScale (S.k (ι n)) δ x.1 * scalarBracketFrequency x.2 := by
        by_contra h
        exact hχ (Real.smoothTransition.zero_of_nonpos (by linarith only [not_lt.mp h]))
      have h₂ := mul_le_mul_of_nonneg_left (fixedRows_bracket_le_two_pi x.2)
        (scale_pos (S.k_pos (ι n)) δ x.1).le
      change 1 / (2 * Real.pi) ≤ _
      rw [div_le_iff₀' hπ]
      calc (1 : ℝ) ≤ _ := h₁.le
        _ ≤ _ := h₂
        _ = _ := by ring
  · have h₁ : 1 - a₁ = (2 + s) / (2 * (1 + s)) := by
      simp only [a₁]
      field_simp
      ring
    rw [h₁]
    simp only [a₁]
    rw [div_div_div_cancel_right₀ (by positivity), div_lt_iff₀ (by positivity)]
    change s < s * (2 + s)
    exact lt_mul_of_one_lt_right hs (by linarith only [hs])

/-- The sign measures of the failure sequence are absolutely continuous with respect to its position
measure, if the covariance holds at all positive slots and the two diagonal measures agree on the
face `k = ∞`. -/
theorem assembleFace_signs_ac (hδ : 0 < δ) (hc₀ : 0 ≤ c₀) {κ : ℝ} (hκ : 0 < κ)
    (hB : ContDiff ℝ ∞ Bcomp)
    (hEll : ∀ p ∈ weylPhaseTorus, ∀ y x, κ * ‖x‖ ^ 2 ≤ inner ℝ x (Bcomp (p, y) x))
    {J : ℝ} (hF : ∀ h ∈ Ioo (0 : ℝ) h₀, (F h).EnergyBounds δ 0 1 J)
    (L : GraphJoinPlateauLimitSymbols (outer + 1)) {V : C(ℝ, ℝ)} (hV : Periodic V (2 * Real.pi))
    {phase : ℕ → ℝ → WeylPhaseAmbient} {H : ℕ → ℝ → ℝ} {θ : ℕ → ℝ → Circle} {Z Y : ℕ → ST → ℂ}
    (E : VanishCloseGapFastExtraction ho Bcomp phase H θ Z Y S.μ)
    (hcov : ∀ s ∈ Ioo (0 : ℝ) 1, VanishClosePositiveSlotCovariance V ho Bcomp phase H θ Z Y
      (vanishCloseGapFrequencyRatio L Bcomp) (fun _ ↦ 1) s)
    (hdiag : (S.μ 0).restrict (graphJoinInfiniteFrequencyFace outer) =
      (S.μ 1).restrict (graphJoinInfiniteFrequencyFace outer)) :
    S.μPlus + S.μMinus ≪ S.μ 0 := by
  obtain ⟨a₁, ha₁, hslot⟩ := S.exists_assembleFace_velocity_slots hδ hc₀ hκ hB hEll hF
  have hf : Continuous (vanishCloseGapFrequencyRatio L Bcomp) :=
    continuous_const.mul (continuous_vanishCloseFactor_carrier L hB.continuous hκ hEll)
  have hvel : S.μ 1 ≪ S.μ 0 := by
    refine Measure.AbsolutelyContinuous.mk fun A hA hA₀ ↦ ?_
    have hu : Measurable fun x : Carrier outer ↦ x.val.2.2.2.1 := measurable_carrier_u
    let A₁ := A ∩ graphJoinInfiniteFrequencyFace outer
    let A₂ := A ∩ (graphJoinFiniteLogFace outer ∩ {x | a₁ ≤ x.val.2.2.2.1})
    have h₁ : S.μ 1 A₁ = 0 := by
      rw [← Measure.restrict_apply hA, ← hdiag, Measure.restrict_apply hA]
      exact measure_mono_null inter_subset_left hA₀
    have h₂ : S.μ 1 A₂ = 0 := E.assembleFace_velocity_ac hV hf
      (vanishCloseGapFrequencyRatio_pos L (Bcomp := Bcomp)) (fun _ ↦ rfl) ⟨fun _ ↦ 1, continuous_const⟩
      (fun _ ↦ one_pos) (fun _ ↦ rfl) ha₁.1
      (hcov (a₁ / 2) ⟨half_pos ha₁.1, (half_lt_self ha₁.1).trans ha₁.2⟩)
      (hA.inter (measurableSet_graphJoinFiniteLogFace.inter (measurableSet_le measurable_const hu)))
      inter_subset_right (measure_mono_null inter_subset_left hA₀)
    have h₃ : S.μ 1 {x : Carrier outer | ¬(x.val.2.2.2.2 = 0 ∨ x.val.2.2.2.1 = 1)} = 0 := S.ae_faces 1
    refine measure_mono_null (fun x hx ↦ ?_) (measure_union_null (measure_union_null h₁ h₂)
      (measure_union_null hslot h₃))
    by_cases hu₁ : x.val.2.2.2.1 = 1
    · exact .inl (.inl ⟨hx, hu₁⟩)
    by_cases hl : x.val.2.2.2.2 = 0
    · by_cases hx₁ : a₁ ≤ x.val.2.2.2.1
      · exact .inl (.inr ⟨hx, ⟨hl, lt_of_le_of_ne (vanishCloseGap_carrier_u x).2 hu₁⟩, hx₁⟩)
      · exact .inr (.inl (not_le.mp hx₁))
    · exact .inr (.inr (not_or.mpr ⟨hl, hu₁⟩))
  rw [S.plus_add_minus]
  exact Measure.smul_absolutelyContinuous.trans
    (Measure.AbsolutelyContinuous.add_left Measure.AbsolutelyContinuous.rfl hvel)

end GraphJoinFailureSequence

end NLW
