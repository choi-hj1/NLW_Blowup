module

public import NLW.Acoustic.GraphJoinSuppliedEndpoint

import NLW.Acoustic.GraphJoinUniformEndpoint
import Mathlib.Tactic.Linarith

/-! # Ellipticity of the realized graph metric for the scheduled level gap

Corollary 6.7(iv), for Lemma 9.4 (scalar level gap), ellipticity input of the scheduled assembly.

* `exists_graph_join_realized_metric_elliptic` supplies the hypothesis `hell`
  of `lpNorm_sq_scheduled_gap_commutator_le_of_rows` for the actual graph
  metric `graphGlobalMatrix … (ψ h)` of the realized trial, with one constant
  for all reference scales `h ∈ (0, hTrial)`.

The pointwise-in-time slice bound for the weighted commutator is not part of
this module; it is replaced by an integrated estimate elsewhere. -/

public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ContDiff FourierTransform InnerProductSpace SchwartzMap

namespace NLW

local notation "ST" => ℝ × Space
local notation "Angles" => ℝ × ℝ
local notation "Slow" => Angles × Space
local notation "Wave" => (Angles × ℝ) × Space

variable {G Y : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
  [MeasureSpace G] [BorelSpace G] [Measure.IsAddHaarMeasure (volume : Measure G)]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  [MeasureSpace Y] [BorelSpace Y] [Measure.IsAddHaarMeasure (volume : Measure Y)]

/-- Corollary 6.7(iv), for Lemma 9.4 (scalar level gap): the lower ellipticity bound `hell` of
`lpNorm_sq_scheduled_gap_commutator_le_of_rows` for the actual graph metric of the realized trial,
with one constant `c > 0` for all reference scales `h ∈ (0, hTrial)` (from
`exists_graph_join_uniform_ramp_constants`). -/
theorem exists_graph_join_realized_metric_elliptic
    {p : ℕ} (rate : Angles) (eG : G ≃L[ℝ] Slow) (eW : Y ≃L[ℝ] Wave)
    (base : Slow → ℝ) {L₁ L₂ δ a₀ r R ε w M t₀ hTrial bTrial μ η : ℝ}
    {P v : ℝ → ℝ} {corr : ℕ → Slow → ℝ} {wave : ℕ → Wave → ℝ}
    (hData : GraphJoinRealizedTrialData p rate eG eW base L₁ L₂ δ a₀ r R ε w M P v corr wave
      t₀ hTrial bTrial μ)
    (hη : 0 < η) (hr : 1 < r) (hw : 0 < w) (hε : 0 < ε) :
    let L := graphTrialBallGraphChart eG
    let Bext := trialBallCoefficientExtension eG 2060 R base
    let Fext := fun i ↦ trialBallCoefficientExtension eG (trialPhaseBallOrder i) R (corr i)
    let ψ (h : ℝ) (q : ST) := graphTrialIndependentSmoothedGraph L Bext Fext
      ((q.1 • rate, acousticScale h δ q.1), q)
    let Rcoeff := r - (r - 1) / 8
    let hrCoeff : 0 < Rcoeff := by dsimp only [Rcoeff]; linarith only [hr]
    let hrCoeffR : Rcoeff < r := by dsimp only [Rcoeff]; linarith only [hr]
    let d := fun h ↦ graphGlobalMatrix t₀ η hrCoeff hrCoeffR (ψ h)
    ∃ c > (0 : ℝ), ∀ h ∈ Ioo (0 : ℝ) hTrial, ∀ (z : ST) (ξ : Space),
      c * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ k, d h i k z * ξ i * ξ k := by
  intro L Bext Fext ψ Rcoeff hrCoeff hrCoeffR d
  rcases hData with ⟨_, _, hP₀, hv₀, hP, hv, _, _, hleast, _, _, _, _, _, _, _, _,
    _, _, _, _, hG103, hG103bd, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hrealize⟩
  obtain ⟨c, _, _, _, hc, _, _, _, _, hmetric⟩ :=
    exists_graph_join_uniform_ramp_constants rate L hη hrCoeff hrCoeffR (half_pos hw) (half_pos hε)
      (graphTrialDensityRate p δ) (fun h hh ↦ (hrealize h hh).2.1) hG103 hG103bd (fun h hh ↦ by
        obtain ⟨_, _, graph, hrad, hgap, hmin, _, _, _, _, hψ, _⟩ := hrealize h hh
        exact ⟨graph, hrad, hmin.ge, hgap.ge, hψ⟩)
  exact ⟨c, hc, fun h hh ↦ (hmetric h hh).1⟩

end NLW
