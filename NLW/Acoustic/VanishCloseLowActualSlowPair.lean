module

public import NLW.Acoustic.VanishCloseMeasureTransportSigned
public import NLW.Acoustic.VanishClosePositiveBasic

import all NLW.Acoustic.GraphJoinRealizedLarge
import all NLW.Scalar.AdjointCoercivity
import NLW.Acoustic.VanishCloseAssembleFaceRestrict
import NLW.Acoustic.VanishCloseFixedRowsFailure
import NLW.Acoustic.VanishCloseLowLimitFace
import NLW.Acoustic.VanishCloseMeasureTransportCompare
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The basic pair along a sequence with a metric root

Section 8.11 and Section 8.8, Lemma 8.11. The measures of the failure sequence belong to the metric
root of the displacement and to the velocity with a cutoff at `h λ ≈ 1`. The low system uses the
displacement itself and the velocity with a cutoff at a lower level `η`. This pair has its own
limits along a further subsequence.

* `MeasureTransportRootData.exists_lowActual_slow`: the limits.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace SchwartzMap Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "CT" => ScalarCoordinates 3
local notation "MST" => (Measure.prod (volume : Measure ℝ) (volume : Measure Space))
local notation "Carrier" o => weylPolynomialTestSet (o + 1) (closedBall (0 : Space) 1)

variable {outer κ β₀ r δ K₀ K : ℝ} {B b : WeylPhaseAmbient × Space → Space →L[ℝ] Space} {h : ℕ → ℝ}
  {phase : ℕ → ℝ → WeylPhaseAmbient} {S : ℕ → Set ℝ} {D : ℕ → Fin 3 → CT → ℝ}
  {g : ℕ → Fin 3 → Fin 3 → CT → ℝ} {v : ℕ → CT → ℂ} {μ : Fin 4 → Measure (Carrier outer)}

/-- Lemma 8.11: along a further subsequence the displacement and the velocity with the cutoff at the
level `η` have slow limits. The measures are carried by unit directions, by the closed ball of the
sources and by the two faces. -/
theorem MeasureTransportRootData.exists_lowActual_slow
    (A : MeasureTransportRootData outer κ β₀ r δ B b h phase S D g v K₀ K μ) (ho : 0 < outer)
    (hbr : ∀ n, adjointBracketNorm (v n) ≤ 1) {η : ℝ} (hη : 0 < η) (hη₁ : η ≤ 1) :
    ∃ (τ : ℕ → ℕ) (K' : ℝ) (μ' : Fin 4 → Measure (Carrier outer)), StrictMono τ ∧
      MeasureTransportSlow ho B (fun n ↦ carrierScale (h (τ n)) δ) (fun n ↦ phase (τ n)) (fun n ↦ h (τ n)) K'
        (fun n ↦ rowsBracketField (v (τ n)))
        (fun n ↦ vanishClosePositiveTransport η (carrierScale (h (τ n)) δ) (D (τ n)) (v (τ n))) μ' := by
  have hS := A.slow ho
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp (hS.small.eventually (eventually_le_nhds hη))
  let ι (n : ℕ) : ℕ := n + n₀
  have hι : Tendsto ι atTop atTop := tendsto_add_atTop_nat n₀
  have hh (n : ℕ) : h (ι n) ∈ Ioc 0 η := ⟨(A.scale_mem _).1, hn₀ _ (Nat.le_add_left n₀ n)⟩
  have hh₀ : Tendsto (fun n ↦ h (ι n)) atTop (𝓝 0) := hS.small.comp hι
  have hz : Tendsto (fun n ↦ scalarL2Norm (v (ι n))) atTop (𝓝 0) := A.mass.comp hι
  let Z (n : ℕ) : ST → ℂ := rowsBracketField (v (ι n))
  let Y (n : ℕ) : ST → ℂ := vanishClosePositiveTransport η (carrierScale (h (ι n)) δ) (D (ι n)) (v (ι n))
  have hZ (n : ℕ) : MeasureTransportField (Z n) := field_bracket (A.test (ι n))
  have hY (n : ℕ) : MeasureTransportField (Y n) :=
    field_positiveTransport η (h (ι n)) δ (A.test (ι n)) (A.coefficients.drift_smooth (ι n))
  have hZf : free_of_bounded_frequencies MST Z :=
    graph_join_large_bracket_escape (fun n ↦ A.test (ι n)) (fun n ↦ hbr (ι n)) hz
  have hYt (χ : 𝓢(Space, ℂ)) (hχ : ∀ x ∈ ball (0 : Space) outer, χ x = 1) :=
    vanishClosePositive_transport_tightness A.damping.le hη hη₁ hh hh₀ (fun n ↦ A.test (ι n))
      (fun n ↦ A.coefficients.drift_smooth (ι n)) χ hχ
      ⟨K₀, fun n ↦ (lpNorm_carrierR_velocity_le (fun t ↦ scale_pos (A.scale_mem (ι n)).1 δ t)
        (A.coefficients.drift_smooth (ι n)) (A.test (ι n)).1 (A.test (ι n)).2.1).trans (A.velocity_le (ι n))⟩
  obtain ⟨χ₁, hχ₁⟩ := exists_schwartz_eq_one_on_ball ho
  obtain ⟨μ', E, hdir, hball, hface⟩ := exists_vanishCloseGapFastExtraction_of_forward (ho := ho)
    A.frame.pos A.frame.smooth A.frame.lower (fun n ↦ hS.phase_measurable (ι n)) (fun n ↦ hS.phase_mem (ι n))
    (fun n ↦ (hh n).1) hh₀ A.damping.le (θ := fun _ _ ↦ 1) (fun _ ↦ measurable_const)
    (fun n ↦ (hZ n).measurable) (fun n ↦ (hY n).measurable) (fun n ↦ (hZ n).forward) (fun n ↦ (hY n).forward)
    hZf (hYt χ₁ hχ₁).2.1
    (fun χ hχ ↦ ⟨graph_join_large_bracket_localized (fun n ↦ A.test (ι n)) hz χ hχ, (hYt χ hχ).2.2⟩)
  refine ⟨fun n ↦ ι (E.τ n), K₀, μ', fun i j hij ↦ Nat.add_lt_add_right (E.strictMono hij) n₀, ?_⟩
  exact
    { scale_measurable := fun n ↦ hS.scale_measurable _
      phase_measurable := fun n ↦ hS.phase_measurable _
      phase_mem := fun n ↦ hS.phase_mem _
      scale := fun n ↦ hS.scale _
      small := hh₀.comp E.strictMono.tendsto_atTop
      first := fun n ↦ hZ _
      second := fun n ↦ hY _
      first_le := fun n ↦ (A.basic_le η _).1
      second_le := fun n ↦ (A.basic_le η _).2
      finite := fun j ↦ by
        have := E.isFiniteMeasure j
        rw [← E.map_snd j]
        exact Measure.isFiniteMeasure_map _ _
      direction := hdir
      ball := hball
      faces := hface
      limit := fun j {_} hq ↦ E.tendsto_slow j hq }

end NLW
