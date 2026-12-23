module

public import NLW.Acoustic.VanishCloseMeasureTransportCompare
public import NLW.Acoustic.VanishCloseMeasureTransportLaw

import all NLW.Acoustic.GraphJoinRealizedLarge
import all NLW.Acoustic.VanishCloseLowLimitFace
import all NLW.Scalar.AdjointCoercivity
import all NLW.Scalar.WeylPolynomialTests
import NLW.Acoustic.VanishCloseLowLimitFast
import NLW.Acoustic.VanishCloseSymbolsSupport
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The transport law of the basic sequence

(8.13), for the sequences of the basic estimate in Section 8.11. An extraction of the first field `Λ
ŵ` and the velocity with a cutoff at `H ⟨ξ⟩ ≈ η` satisfies the transport law above a positive
magnitude if `η` is small and the finite-scale balances hold.

* `VanishCloseAssembleBasic.exists_slow`: the extraction in the form of slow limits.
* `VanishCloseAssembleBalances.basic_transport`: the transport law.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace NNReal ENNReal SchwartzMap Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "CT" => ScalarCoordinates 3
local notation "MST" => (Measure.prod (volume : Measure ℝ) (volume : Measure Space))
local notation "Carrier" o => weylPolynomialTestSet (o + 1) (closedBall (0 : Space) 1)

variable {outer : ℝ} {ho : 0 < outer} {Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space} {κ δ c : ℝ}
  {rate : ℝ × ℝ} {L₁ L₂ : ℝ} {h : ℕ → ℝ} {v : ℕ → CT → ℂ} {D : ℕ → Fin 3 → CT → ℝ}
  (hκ : 0 < κ) (hB : ContDiff ℝ ∞ Bcomp)
  (hell : ∀ p ∈ weylPhaseTorus, ∀ y x, κ * ‖x‖ ^ 2 ≤ inner ℝ x (Bcomp (p, y) x)) (hδ : 0 ≤ δ)
  (hh : ∀ n, h n ∈ Ioc (0 : ℝ) 1) (hh₀ : Tendsto h atTop (𝓝 0))
  (hv : ∀ n, IsAdjointTest (graphJoinTestBall outer) (v n)) (hb : ∀ n, adjointBracketNorm (v n) ≤ 1)
  (hz : Tendsto (fun n ↦ scalarL2Norm (v n)) atTop (𝓝 0)) (hD : ∀ n i, ContDiff ℝ ∞ (D n i))
  (hsat : ∃ M, ∀ n, lpNorm (fun z : ST ↦ carrierR (carrierScale (h n) δ z.1)
    (adjointAngularFrequency z.2) • scalarSpatialFourier (scalarTransport (D n) (v n)) z) 2 MST ≤ M)

include hδ hh hh₀ hv hb hz hD hsat

/-- An extraction of the basic sequence, along a further subsequence, in the form of slow limits. Its measures are
carried by unit directions, by the closed ball of the sources and by the two faces. -/
theorem VanishCloseAssembleBasic.exists_slow {η : ℝ} (hη : η ∈ Ioc (0 : ℝ) 1) {ϑ : ℕ → ℕ}
    {μ : Fin 4 → Measure (Carrier outer)} {p m : Measure (Carrier outer)}
    (A : VanishCloseAssembleBasic ho Bcomp δ rate L₁ L₂ h v D η ϑ μ p m) :
    ∃ ι : ℕ → ℕ, StrictMono ι ∧ ∃ K : ℝ, MeasureTransportSlow ho Bcomp (fun n ↦ carrierScale (h (ι n)) δ)
      (fun _ ↦ graphJoinLargeRebasedPhase rate L₁ L₂ 0) (fun n ↦ h (ι n)) K
      (fun n ↦ rowsBracketField (v (ι n)))
      (fun n ↦ vanishClosePositiveTransport η (carrierScale (h (ι n)) δ) (D (ι n)) (v (ι n))) μ := by
  obtain ⟨E⟩ := A.extraction
  have hσ : StrictMono fun n ↦ ϑ (E.τ n) := A.strictMono.comp E.strictMono
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp
    ((hh₀.comp hσ.tendsto_atTop).eventually (eventually_le_nhds hη.1))
  let ι (n : ℕ) : ℕ := ϑ (E.τ (n + n₀))
  have hshift : Tendsto (fun n : ℕ ↦ n + n₀) atTop atTop := tendsto_add_atTop_nat n₀
  have hι : StrictMono ι := hσ.comp fun _ _ hab ↦ Nat.add_lt_add_right hab n₀
  have hhι (n : ℕ) : h (ι n) ∈ Ioc 0 η := ⟨(hh _).1, hn₀ _ (Nat.le_add_left n₀ n)⟩
  have hhι₀ : Tendsto (fun n ↦ h (ι n)) atTop (𝓝 0) := hh₀.comp hι.tendsto_atTop
  have hzι : Tendsto (fun n ↦ scalarL2Norm (v (ι n))) atTop (𝓝 0) := hz.comp hι.tendsto_atTop
  obtain ⟨M, hM⟩ := hsat
  let phase := graphJoinLargeRebasedPhase rate L₁ L₂ 0
  let Z (n : ℕ) : ST → ℂ := rowsBracketField (v (ι n))
  let Y (n : ℕ) : ST → ℂ := vanishClosePositiveTransport η (carrierScale (h (ι n)) δ) (D (ι n)) (v (ι n))
  have hphase : Measurable phase := by
    apply Continuous.measurable
    unfold phase graphJoinLargeRebasedPhase
    fun_prop
  have hHc (n : ℕ) : Continuous (carrierScale (h (ι n)) δ) := scale_continuous _ δ
  -- the two fields
  have hZ (n : ℕ) : MeasureTransportField (Z n) := field_bracket (hv (ι n))
  have hY (n : ℕ) : MeasureTransportField (Y n) := field_positiveTransport η (h (ι n)) δ (hv (ι n)) (hD (ι n))
  have hZf : free_of_bounded_frequencies MST Z :=
    graph_join_large_bracket_escape (fun n ↦ hv (ι n)) (fun n ↦ hb (ι n)) hzι
  have hYt (κ : 𝓢(Space, ℂ)) (hκ : ∀ x ∈ ball (0 : Space) outer, κ x = 1) :=
    vanishClosePositive_transport_tightness hδ hη.1 hη.2 hhι hhι₀ (fun n ↦ hv (ι n)) (fun n ↦ hD (ι n)) κ hκ
      ⟨M, fun n ↦ hM (ι n)⟩
  obtain ⟨κ₁, hκ₁⟩ := exists_schwartz_eq_one_on_ball ho
  have hYf : free_of_bounded_frequencies MST Y := (hYt κ₁ hκ₁).2.1
  obtain ⟨K₁, hK₁⟩ := hZf.2.1
  obtain ⟨K₂, hK₂⟩ := hYf.2.1
  -- the limits and the measures
  have hlim (j : Fin 4) {q : WeylTestAmbient → ℝ} (hq : ContDiff ℝ ∞ q) :
      Tendsto (fun n ↦ evaluatedWeylPairing (volume : Measure ℝ) Bcomp
        (graphSourceCutoff ho (lt_add_one outer)) (fun x ↦ 1 - graphSourceCutoff zero_lt_one one_lt_two x) q
        phase (carrierScale (h (ι n)) δ) (fun a ↦ max 1 (Real.log (1 / carrierScale (h (ι n)) δ a)))
        (weylLpPolarization (Z n) (Y n) j)) atTop (𝓝 (∫ x : Carrier outer, q x ∂μ j)) :=
    (E.tendsto_slow j hq).comp hshift
  have hfin (j : Fin 4) : IsFiniteMeasure (μ j) := by
    have := E.isFiniteMeasure j
    rw [← E.map_snd j]
    exact Measure.isFiniteMeasure_map _ _
  have hpol₀ (j : Fin 4) (n : ℕ) (t : ℝ) (ht : t < 0) (ξ : Space) :
      weylLpPolarization (Z n) (Y n) j (t, ξ) = 0 := by
    fin_cases j <;> simp [weylLpPolarization, Pi.add_apply, Pi.smul_apply, (hZ n).forward t ht ξ,
      (hY n).forward t ht ξ]
  have hface (j : Fin 4) := ae_unit_direction_and_faces_of_forward (ho := ho) (B := Bcomp)
    (phase := fun _ ↦ phase) (k := fun n ↦ h (ι n)) (μ := μ j) (fun n ↦ (hhι n).1) hhι₀ hδ
    (hpol₀ j) fun q hq ↦ hlim j hq
  -- the ball of the sources
  obtain ⟨hχs, hχc, -, -, hχ₁⟩ := graph_source_cutoff_spec ho (lt_add_one outer)
  obtain ⟨hρc, hhi⟩ := vanishClose_frequencyCutoff_spec
  have hball₀ : ∀ᵐ x ∂μ 0, ‖x.val.2.1‖ ≤ outer :=
    ae_norm_le_of_evaluatedWeyl_limit ho (μ 0) hχs hχc (fun x hx ↦ hχ₁ x (ball_subset_closedBall hx)) hρc
      zero_le_two hhi hZf (fun n ↦ (hZ n).measurable)
      (fun κ hκ ↦ graph_join_large_bracket_localized (fun n ↦ hv (ι n)) hzι κ hκ) (fun {_} hq ↦ hlim 0 hq)
  have hball₁ : ∀ᵐ x ∂μ 1, ‖x.val.2.1‖ ≤ outer :=
    ae_norm_le_of_evaluatedWeyl_limit ho (μ 1) hχs hχc (fun x hx ↦ hχ₁ x (ball_subset_closedBall hx)) hρc
      zero_le_two hhi hYf (fun n ↦ (hY n).measurable) (fun κ hκ ↦ (hYt κ hκ).2.2) (fun {_} hq ↦ hlim 1 hq)
  have hball (j : Fin 4) : ∀ᵐ x ∂μ j, ‖x.val.2.1‖ ≤ outer := by
    have hm : MeasurableSet {x : Carrier outer | ‖x.val.2.1‖ ≤ outer}ᶜ :=
      (measurableSet_le (continuous_snd.fst.comp continuous_subtypeVal).norm.measurable
        measurable_const).compl
    have h (i : Fin 4) := E.map_snd i ▸ Measure.map_apply (μ := E.ν i) measurable_snd hm
    have hz := lowLimit_polarization_null E.isFiniteMeasure E.posSemidef (measurable_snd hm)
      ((h 0).symm.trans hball₀) ((h 1).symm.trans hball₁) j
    exact (h j).trans hz
  exact ⟨ι, hι, max K₁ K₂,
    { scale_measurable := fun n ↦ (hHc n).measurable
      phase_measurable := fun _ ↦ hphase
      phase_mem := fun _ t ↦ graph_join_large_rebased_phase_mem rate L₁ L₂ 0 t
      scale := fun n t ht ↦ ⟨scale_pos (hhι n).1 δ t, (carrierScale_mem_Icc (hhι n).1.le hδ ht).2⟩
      small := hhι₀
      first := hZ
      second := hY
      first_le := fun n ↦ (hK₁ n).trans (le_max_left _ _)
      second_le := fun n ↦ (hK₂ n).trans (le_max_right _ _)
      finite := hfin
      direction := fun j ↦ (hface j).1
      ball := hball
      faces := fun j ↦ (hface j).2
      limit := fun j {_} hq ↦ hlim j hq }⟩

include hκ hB hell

/-- (8.13), for the basic sequence: the field `transport` of `VanishCloseAssembleBasicInputs`. If
the finite-scale balances hold for the scales `h n e ^ (-δ t)` and the rebased phase, then for every
positive magnitude `b` and all small `η` the measures of every extraction with the cutoff at `η`
satisfy the transport law above `b`. The limiting symbols have eight derivatives and flat exterior.
-/
theorem VanishCloseAssembleBalances.basic_transport (L : GraphJoinPlateauLimitSymbols (outer + 1)) {r r' : ℝ}
    (hL : VanishCloseMeasureTransportSymbols L r) (hr : r + 1 ≤ r')
    (hbal : VanishCloseAssembleBalances L r' δ c (fun n ↦ carrierScale (h n) δ)
      (fun _ ↦ graphJoinLargeRebasedPhase rate L₁ L₂ 0) v D) :
    ∀ b > (0 : ℝ), ∃ η₀ > (0 : ℝ), ∀ η ∈ Ioc 0 η₀,
      ∀ (ϑ : ℕ → ℕ) (μ : Fin 4 → Measure (Carrier outer)) (p m : Measure (Carrier outer)),
      VanishCloseAssembleBasic ho Bcomp δ rate L₁ L₂ h v D η ϑ μ p m →
      vanishCloseWindowSignedLawAbove b (L.field δ c)
        (vanishCloseFiniteMeasure outer ((assembleFacePosition L (μ 0)).map
          (vanishCloseRescale L Bcomp)) fun _ ↦ 1)
        (vanishCloseFiniteMeasure outer ((assembleFaceCurrent L p m true).map
          (vanishCloseRescale L Bcomp)) fun _ ↦ 1)
        (vanishCloseFiniteMeasure outer ((assembleFaceCurrent L p m false).map
          (vanishCloseRescale L Bcomp)) fun _ ↦ 1) := by
  intro b hb₀
  obtain ⟨β, hβ, hlaw⟩ := exists_measureTransport_law L ho hκ hB.continuous hell hL hr hb₀
  refine ⟨min 1 (β / 4), lt_min one_pos (by positivity), fun η hη ϑ μ p m A ↦ ?_⟩
  have hη₁ : η ∈ Ioc (0 : ℝ) 1 := ⟨hη.1, hη.2.trans (min_le_left _ _)⟩
  have hηβ : 4 * η ≤ β := by linarith only [hη.2.trans (min_le_right _ _)]
  obtain ⟨ι, hι, K, S⟩ := A.exists_slow hδ hh hh₀ hv hb hz hD hsat hη₁
  obtain ⟨M, hM⟩ := hsat
  have hp := A.finite_plus
  have hm := A.finite_minus
  have hlim := S.transportLimits hκ hB hell hδ hη.1 hηβ (fun n ↦ hh (ι n)) (fun n ↦ hv (ι n))
    (fun n ↦ hD (ι n)) ⟨M, fun n ↦ hM (ι n)⟩ hp hm A.difference
  -- the sign measures are carried by the same sets as the two position measures
  have hsum (P : (Carrier outer) → Prop) (h₀ : ∀ᵐ x ∂μ 0, P x) (h₁ : ∀ᵐ x ∂μ 1, P x) :
      (∀ᵐ x ∂p, P x) ∧ ∀ᵐ x ∂m, P x := by
    have h : ∀ᵐ x ∂(p + m), P x := by
      rw [A.sum]
      exact Measure.ae_smul_measure (ae_add_measure_iff.mpr ⟨h₀, h₁⟩) _
    exact ae_add_measure_iff.mp h
  have hs (j : Fin 4) : ∀ᵐ x ∂μ j, ‖x.val.2.2.1‖ = 1 ∧ ‖x.val.2.1‖ ≤ outer :=
    (S.direction j).and (S.ball j)
  obtain ⟨hsp, hsm⟩ := hsum _ (hs 0) (hs 1)
  exact hlaw (S.finite 0) hp hm (hs 0) hsp hsm hlim (hbal.comp hι.tendsto_atTop)

end NLW
