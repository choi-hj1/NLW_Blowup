module

public import NLW.Acoustic.VanishCloseFixedRowsFailureRealized
public import NLW.Acoustic.VanishClosePositiveFailure

import all NLW.Acoustic.GraphJoinRealizedLarge
import NLW.Acoustic.GraphJoinSignedMetric

/-! # Gap nullity for the failure sequence of the realized trial

Lemma 8.9 and step 3 of the proof of Lemma 8.10, with the windows of (2.20). The covariance at
positive slots, the energy bounds and the metric bounds hold for the failure sequence of the
realized trial. So its sign measures have no mass on the windows of (2.20), under the hypotheses of
the theorem. Here the windows are those of (2.20) divided by `2 π`, since the slot is `H |ξ|_b`
without the factor `2 π`.

* `exists_fixedRows_failure_realized_windows`: the zero-mass condition on the windows.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "Angles" => ℝ × ℝ
local notation "Slow" => Angles × Space
local notation "Wave" => (Angles × ℝ) × Space

variable {G Y : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
  [MeasureSpace G] [BorelSpace G] [Measure.IsAddHaarMeasure (volume : Measure G)]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  [MeasureSpace Y] [BorelSpace Y] [Measure.IsAddHaarMeasure (volume : Measure Y)]

/-- Lemma 8.9 and step 3 of the proof of Lemma 8.10, with the windows of (2.20): the zero-mass
condition on the windows for the sign measures of the failure sequence of the realized trial. The
windows, which are those of (2.20) divided by `2 π`, depend only on `p` and on the oscillator. The
hypotheses are the data of the realized trial, the inputs on its base, the ellipticity of the
comparison metric, and a lower bound `0 ≤ c₀` of the shift. -/
theorem exists_fixedRows_failure_realized_windows :
    ∃ M : ℝ, 1 ≤ M ∧ ∃ p₀ : ℕ, 3 ≤ p₀ ∧
      ∀ {p : ℕ} {P g : ℝ → ℝ}, Odd p → p₀ ≤ p →
        (∀ t, HasDerivAt P (g t) t) → (∀ t, HasDerivAt g (-(P t ^ p)) t) → 0 < P 0 → g 0 = 0 →
        IsLeast {r : ℝ | 0 < r ∧ Periodic P r} (2 * Real.pi) →
        ∃ n v : ℕ → ℝ,
          (∀ j, 0 < v j) ∧ (∀ j, v j < n j) ∧ Monotone n ∧ (∀ t, ∃ j, t < n j) ∧
          (∀ j, n (j + 1) + v (j + 1) ≤ M * (n j - v j)) ∧
          ∀ {outer : ℝ} (ho : 0 < outer) {Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space}
            {κ : ℝ} (_ : 0 < κ) (_ : ContDiff ℝ ∞ Bcomp)
            (_ : ∀ q ∈ weylPhaseTorus, ∀ y x, κ * ‖x‖ ^ 2 ≤ ⟪x, Bcomp (q, y) x⟫_ℝ)
            (rate : Angles) (eG : G ≃L[ℝ] Slow) (eW : Y ≃L[ℝ] Wave) (base : Slow → ℝ)
            {L₁ L₂ δ a₁ r R ε w M' t₀ h₀ b μ η q c₀ c₁ : ℝ}
            {corr : ℕ → Slow → ℝ} {wave : ℕ → Wave → ℝ}
            (hData : GraphJoinRealizedTrialData p rate eG eW base L₁ L₂ δ a₁ r R ε w M' P g corr wave
              t₀ h₀ b μ) (hA : GraphJoinBaseInputs p rate L₁ L₂ δ R ε base) (hrR : r ≤ R)
            (_ : 0 < η) (hq : 0 < q) (hqr : q < r) (_ : 0 < w) (_ : 0 ≤ c₀),
          let ψ (h : ℝ) (z : ST) := graphTrialIndependentSmoothedGraph (graphTrialBallGraphChart eG)
            (graphJoinTrialBase eG R base) (graphJoinTrialCorr eG R corr)
            ((z.1 • rate, acousticScale h δ z.1), z)
          let Φ := fun h ↦ graphTrialSmoothedProfile (graphTrialBallWaveChart eW)
            (P ∘ graphTrialBallFastAngle eW)
            (fun i ↦ trialBallCoefficientExtension eW (trialWaveBallOrder i) R (wave i)) ∘
              graphTrialClock rate h δ
          let B := fun h i z ↦ graphGlobalDrift t₀ η hq hqr (ψ h) z i
          let d := fun h ↦ graphGlobalMatrix t₀ η hq hqr (ψ h)
          let W := fun h ↦ graphGlobalPotential t₀ η hq hqr p (ψ h) (Φ h)
            (sourceScheduleScale h δ) (fun s ↦ P (1 / (δ * sourceScheduleScale h δ s)))
          let F := fun h ↦ graphJoinFrozenProfiles δ h (B h) (d h) (W h) fun t ↦ (p : ℝ) * P t ^ (p - 1)
          let m (h s a : ℝ) (i j : Fin 3) (y : Space) := d h i j (a + s, y)
          let L := graphJoinTrialSymbols hq hqr hrR hA hData (outer + 1)
          ∀ S : GraphJoinFailureSequence δ h₀ c₀ c₁ (t₀ + 2 * η) outer ho rate L₁ L₂ Bcomp F m,
          ∀ j, ∀ᵐ x ∂(S.μPlus.map (vanishCloseRescale L Bcomp) +
              S.μMinus.map (vanishCloseRescale L Bcomp)),
            x ∈ graphJoinFiniteLogFace outer → 2 * v j ≤ |graphJoinCompactMagnitude x.val - n j| := by
  obtain ⟨M, hM, p₀, hp₀, hwin⟩ := exists_vanishClosePositive_failure_windows
  refine ⟨M, hM, p₀, hp₀, ?_⟩
  intro p P g hp hpp hP hg hP₀ hg₀ hleast
  have hVc : Continuous fun t ↦ (p : ℝ) * P t ^ (p - 1) :=
    continuous_const.mul ((continuous_iff_continuousAt.mpr fun t ↦ (hP t).continuousAt).pow _)
  obtain ⟨n, v, hv, hvn, hmono, hunb, hratio, hnull⟩ := hwin hp hpp hP hg hP₀ hg₀ hleast hVc
  refine ⟨n, v, hv, hvn, hmono, hunb, hratio, ?_⟩
  intro outer ho Bcomp κ hκ hBc hell rate eG eW base L₁ L₂ δ a₁ r R ε w M' t₀ h₀ b μ η q c₀ c₁ corr wave
    hData hA hrR hη hq hqr hw hc₀ ψ Φ B d W F m L S
  have hδ : 0 < δ := hA.2.2.1
  obtain ⟨a₀, ha₀, hslot⟩ := hnull (ho := ho) L hBc hκ hell
  obtain ⟨J, -, hcoeff⟩ := exists_graph_join_realized_large_family_energy
    rate eG eW base hData hδ hη hq hqr hw hA.2.2.2.2.1
  obtain ⟨κ₀, B₀, hκ₀, hB₀, hK, ⟨y₀, hy₀⟩, hmet⟩ := exists_graph_join_realized_rebased_metric_data
    rate eG eW base hData hη hq hqr hw hA.2.2.2.2.1
  exact hslot S hδ hc₀ (fun h hh ↦ (hcoeff h hh).1) hK hy₀ hB₀ hκ₀ hmet
    (vanishClosePositiveSlotCovariance_failure_realized ho hκ hBc hell ha₀ rate eG eW base hData hA hrR
      hη hq hqr hw hc₀ hVc S)

end NLW
