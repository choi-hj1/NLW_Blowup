module

public import NLW.Acoustic.VanishCloseAssembleFaceCoefficients
public import NLW.Acoustic.VanishCloseBandSumInfinite
public import NLW.Acoustic.VanishCloseHighFaceTrial

import all NLW.Acoustic.GraphJoinRealizedEndpoint
import all NLW.Acoustic.GraphJoinRealizedLarge
import NLW.Acoustic.GraphJoinSignedMetric
import NLW.Acoustic.VanishCloseSymbolsSupport
import Mathlib.Tactic.Linarith

/-! # The finite-scale statements on `k = ∞` for the realized trial

Steps 2 and 3 of the proof of Proposition 8.1: for the realized trial with a large odd exponent the
finite-scale statements on the face `k = ∞` hold for every failure sequence, with tests supported in
a ball of any radius. The hypotheses on the coefficients, on the symbols, on the potential and on
the support of the sign measures are those of the trial.

* `exists_assembleFace_infiniteBalances`: the statements `VanishCloseInfiniteBalances`.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "Slow" => (ℝ × ℝ) × Space
local notation "Wave" => ((ℝ × ℝ) × ℝ) × Space

variable {G Y : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
  [MeasureSpace G] [BorelSpace G] [Measure.IsAddHaarMeasure (volume : Measure G)]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  [MeasureSpace Y] [BorelSpace Y] [Measure.IsAddHaarMeasure (volume : Measure Y)]

/-- Steps 2 and 3 of the proof of Proposition 8.1: there is a numerical `p₀` such that for every odd
`p ≥ p₀` the finite-scale statements on the face `k = ∞` hold for the failure sequences of the
realized trial with nonnegative shifts, for a strip factor `τ > 0`. The hypotheses are the realized
trial data, the base inputs and the regularity and ellipticity of the comparison metric. The radius
`outer` of the tests is arbitrary. -/
theorem exists_assembleFace_infiniteBalances :
    ∃ p₀ : ℕ, 3 ≤ p₀ ∧ ∀ {p : ℕ}, Odd p → p₀ ≤ p →
      ∀ {δ h₀ c₀ c₁ a r R₀ ε w M t₀ b μ q outer L₁ L₂ : ℝ} {ho : 0 < outer} {rate : ℝ × ℝ}
        {eG : G ≃L[ℝ] Slow} {eW : Y ≃L[ℝ] Wave} {base : Slow → ℝ} {P v : ℝ → ℝ} {corr : ℕ → Slow → ℝ}
        {wave : ℕ → Wave → ℝ} {Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space} {κ : ℝ}
        (hq : 0 < q) (hqr : q < r) (hrR : r ≤ R₀) (hA : GraphJoinBaseInputs p rate L₁ L₂ δ R₀ ε base)
        (hData : GraphJoinRealizedTrialData p rate eG eW base L₁ L₂ δ a r R₀ ε w M P v corr wave
          t₀ h₀ b μ), 0 < w → 0 < ε → 0 < δ → 0 ≤ c₀ → 0 < κ → ContDiff ℝ ∞ Bcomp →
        (∀ q ∈ weylPhaseTorus, ∀ y x, κ * ‖x‖ ^ 2 ≤ inner ℝ x (Bcomp (q, y) x)) → ∀ {η : ℝ}, 0 < η →
      let ψ (h : ℝ) (z : ST) := graphTrialIndependentSmoothedGraph (graphTrialBallGraphChart eG)
        (graphJoinTrialBase eG R₀ base) (graphJoinTrialCorr eG R₀ corr)
        ((z.1 • rate, acousticScale h δ z.1), z)
      let Φ := fun h ↦ graphTrialSmoothedProfile (graphTrialBallWaveChart eW)
        (P ∘ graphTrialBallFastAngle eW)
        (fun i ↦ trialBallCoefficientExtension eW (trialWaveBallOrder i) R₀ (wave i)) ∘
          graphTrialClock rate h δ
      let B := fun h i z ↦ graphGlobalDrift t₀ η hq hqr (ψ h) z i
      let d := fun h ↦ graphGlobalMatrix t₀ η hq hqr (ψ h)
      let W := fun h ↦ graphGlobalPotential t₀ η hq hqr p (ψ h) (Φ h)
        (sourceScheduleScale h δ) (fun s ↦ P (1 / (δ * sourceScheduleScale h δ s)))
      let V := fun θ ↦ (p : ℝ) * P θ ^ (p - 1)
      ∀ S : GraphJoinFailureSequence δ h₀ c₀ c₁ (t₀ + 2 * η) outer ho rate L₁ L₂ Bcomp
          (fun h ↦ graphJoinFrozenProfiles δ h (B h) (d h) (W h) V)
          (fun h s a i j y ↦ d h i j (a + s, y)),
        ∃ τ > 0, S.VanishCloseInfiniteBalances (graphJoinTrialSymbols hq hqr hrR hA hData (outer + 1)) τ δ
          S.cStar := by
  obtain ⟨p₀, hp₀, hosc⟩ := exists_infiniteBalances_oscillator
  refine ⟨p₀, hp₀, ?_⟩
  intro p hp hpp δ h₀ c₀ c₁ a r R₀ ε w M t₀ b μ q outer L₁ L₂ ho rate eG eW base P v corr wave Bcomp κ hq hqr
    hrR hA hData hw hε hδ hc₀ hκ hB hEll η hη ψ Φ B d W V S
  have hData' := hData
  obtain ⟨-, -, hP₀, hv₀, hP, hv, -, -, hleast, -⟩ := hData'
  obtain ⟨ha, hbal⟩ := hosc hp hpp hP hv hP₀ hv₀ hleast
  obtain ⟨D, κ₀, K₀, hS⟩ := exists_vanishCloseBandSumCoefficients_trial (eG := eG) (eW := eW) (base := base)
    (corr := corr) (wave := wave) hq hqr hData hw hε hδ hc₀ hη S
  obtain ⟨κ₁, B₀, hκ₁, hB₀, hK, ⟨y₀, hy₀⟩, hmet⟩ := exists_graph_join_realized_rebased_metric_data
    rate eG eW base hData hη hq hqr hw hε
  exact ⟨_, mul_pos Real.two_pi_pos ha, hbal (fun _ ↦ 0) hS
    (vanishCloseHighSymbols_trial hq hqr hrR hA hData hw hδ hη S) hκ hB hEll
    (S.ae_norm_le_of_metric_bounds hδ hc₀ hS.energy hK hy₀ hB₀ hκ₁ hmet)
    (rapidPotential_frozenProfiles S)⟩

end NLW
