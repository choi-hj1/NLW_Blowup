module

public import NLW.Acoustic.VanishCloseFixedRowsFailureSequence
public import NLW.Acoustic.VanishCloseGapExtractionFace
public import NLW.Acoustic.VanishCloseSymbolsActual

import NLW.Acoustic.VanishCloseFixedRowsBasic
import NLW.Acoustic.VanishCloseFixedRowsRealized
import NLW.Acoustic.VanishCloseFixedRowsTrial
import all NLW.Acoustic.GraphJoinRealizedLarge
import Mathlib.Tactic.Linarith

/-! # The covariance of the failure pair of the realized trial

Lemmas 8.8 and 8.9, for the failure sequence of the realized endpoint estimate. The metric of the
graph at the shifted times converges to the metric of the torus, the energy bounds are uniform, and
the residual tends to zero. So the covariance holds at every positive slot, with the normalization
`1`.

* `vanishClosePositiveSlotCovariance_failure_realized`: the covariance.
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

/-- Lemmas 8.8 and 8.9: the covariance at the positive slot `a₀` for the pair of the failure
sequence of the realized trial. The data and the profiles are those of
`GraphJoinFailureSequence.exists_of_failure`, for an arbitrary cutoff radius `q < r`. No property of
the evolution or of the rows is a hypothesis; the sequence `S` is. -/
theorem vanishClosePositiveSlotCovariance_failure_realized {outer : ℝ} (ho : 0 < outer)
    {Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space} {κ : ℝ} (hκ : 0 < κ)
    (hBc : ContDiff ℝ ∞ Bcomp)
    (hell : ∀ q ∈ weylPhaseTorus, ∀ y x, κ * ‖x‖ ^ 2 ≤ ⟪x, Bcomp (q, y) x⟫_ℝ)
    {a₀ : ℝ} (ha₀ : a₀ ∈ Ioo (0 : ℝ) 1)
    {p : ℕ} (rate : Angles) (eG : G ≃L[ℝ] Slow) (eW : Y ≃L[ℝ] Wave)
    (base : Slow → ℝ) {L₁ L₂ δ a₁ r R ε w M t₀ h₀ b μ η q c₀ c₁ : ℝ} {P g : ℝ → ℝ}
    {corr : ℕ → Slow → ℝ} {wave : ℕ → Wave → ℝ}
    (hData : GraphJoinRealizedTrialData p rate eG eW base L₁ L₂ δ a₁ r R ε w M P g corr wave
      t₀ h₀ b μ) (hA : GraphJoinBaseInputs p rate L₁ L₂ δ R ε base) (hrR : r ≤ R)
    (hη : 0 < η) (hq : 0 < q) (hqr : q < r) (hw : 0 < w) (hc₀ : 0 ≤ c₀)
    (hVc : Continuous fun t ↦ (p : ℝ) * P t ^ (p - 1)) :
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
    let V : C(ℝ, ℝ) := ⟨fun t ↦ (p : ℝ) * P t ^ (p - 1), hVc⟩
    let F := fun h ↦ graphJoinFrozenProfiles δ h (B h) (d h) (W h) fun t ↦ (p : ℝ) * P t ^ (p - 1)
    let m (h s a : ℝ) (i j : Fin 3) (y : Space) := d h i j (a + s, y)
    let L := graphJoinTrialSymbols hq hqr hrR hA hData (outer + 1)
    ∀ S : GraphJoinFailureSequence δ h₀ c₀ c₁ (t₀ + 2 * η) outer ho rate L₁ L₂ Bcomp F m,
      VanishClosePositiveSlotCovariance V ho Bcomp
        (fun n ↦ graphJoinLargeRebasedPhase rate L₁ L₂ (S.s (S.σ n)))
        (fun n ↦ carrierScale (S.k (S.σ n)) δ) (fun n ↦ vanishCloseGapAngle δ (S.k (S.σ n)))
        (fun n ↦ (graphJoinMetricSignedPair (m (S.h (S.σ n)) (S.s (S.σ n))) (F (S.h (S.σ n))) δ
          (S.k (S.σ n)) (S.v (S.σ n))).1)
        (fun n ↦ (graphJoinSignedBracketPair (F (S.h (S.σ n))) δ (S.k (S.σ n)) (S.v (S.σ n))).2)
        (vanishCloseGapFrequencyRatio L Bcomp) (fun _ ↦ 1) a₀ := by
  intro ψ Φ B d W V F m L S
  have hδ : 0 < δ := hA.2.2.1
  obtain ⟨-, -, -, β, -, hfr⟩ := exists_fixedRows_level ho hκ hBc hell ha₀.1
  obtain ⟨κ₁, hκ₁, hlim⟩ := exists_fixedRowsLimit_trial hq hqr hrR hA hData (outer + 1)
  obtain ⟨κ', hκ', hle, hB⟩ := hfr κ₁ hκ₁
  have hb := hlim κ' hle
  obtain ⟨J, hJ, hcoeff⟩ := exists_graph_join_realized_large_family_energy
    rate eG eW base hData hδ hη hq hqr hw hA.2.2.2.2.1
  have hper : Periodic V (2 * Real.pi) := by
    rcases hData with ⟨_, _, _, _, _, _, _, _, hleast, _⟩
    intro t
    change (p : ℝ) * P (t + 2 * Real.pi) ^ (p - 1) = (p : ℝ) * P t ^ (p - 1)
    rw [hleast.1.2 t]
  have hh (n : ℕ) : S.h (S.σ n) ∈ Ioo (0 : ℝ) h₀ := (S.mem (S.σ n)).1
  have hco := fixedRowsCoefficients_trial hq hqr hrR hA hData (outer + 1) hw hη
    (h := fun n ↦ S.h (S.σ n)) (s := fun n ↦ S.s (S.σ n)) hh
    (S.tendsto_k.comp S.strictMono.tendsto_atTop)
    (fun n i ↦ (hcoeff _ (hh n)).2.1 i) (fun n i j ↦ (hcoeff _ (hh n)).2.2 i j)
  have he (n : ℕ) := graphJoinFrozenProfiles_eq_fixedRows (s := S.s (S.σ n)) (hh n).1 hδ
    (B (S.h (S.σ n))) (d (S.h (S.σ n))) (W (S.h (S.σ n))) fun t ↦ (p : ℝ) * P t ^ (p - 1)
  have hD : (fun n ↦ (F (S.h (S.σ n))).B δ 0 1 (S.k (S.σ n)) 0) = fun n i x ↦
      B (S.h (S.σ n)) i (levelPhysicalCoordinates (adjointTimeRebase (S.s (S.σ n)) x)) :=
    funext fun n ↦ (he n).1
  have hd : (fun n ↦ (F (S.h (S.σ n))).b δ 0 1 (S.k (S.σ n)) 0) = fun n i j x ↦
      d (S.h (S.σ n)) i j (levelPhysicalCoordinates (adjointTimeRebase (S.s (S.σ n)) x)) :=
    funext fun n ↦ (he n).2
  refine S.covariance_of_coefficients hper hB hb ha₀ hδ hc₀ (fun h hh ↦ (hcoeff h hh).1)
    (fun h ↦ rfl) ?_ fun x ↦ (vanishCloseGapRatio_eq_fixedRows hB L hb x).1
  rw [hD, hd]
  exact hco

end NLW
