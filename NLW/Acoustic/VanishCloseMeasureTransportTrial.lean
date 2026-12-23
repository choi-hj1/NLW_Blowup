module

public import NLW.Acoustic.VanishCloseFixedRowsTrial
public import NLW.Acoustic.VanishCloseMeasureTransportSymbols

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The limiting symbols of the realized trial

(8.13): the limiting metric and drift of the realized trial have eight derivatives in the phase and
the position, are flat outside of a ball, and the metric is symmetric.

* `measureTransportSymbols_trial`: the hypotheses on the limiting symbols of the transport law.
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

/-- The entries of the extended spatial metric are symmetric. -/
theorem graphHighJetMetric_entry_symm (margin : ℝ) (χ : Space → ℝ) (d : ST →L[ℝ] ℝ) (y : Space)
    (i j : Fin 3) : graphHighJetMetric margin χ d y (EuclideanSpace.single j 1) i =
      graphHighJetMetric margin χ d y (EuclideanSpace.single i 1) j := by
  have h (i j : Fin 3) : graphHighJetMetric margin χ d y (EuclideanSpace.single j 1) i =
      (if i = j then 1 else 0) + χ y * ((graphHighJetPrincipal d y i.succ 0 *
        graphHighPrincipalInv margin (graphHighJetPrincipal d y 0 0)) * (graphHighJetPrincipal d y j.succ 0 *
          graphHighPrincipalInv margin (graphHighJetPrincipal d y 0 0)) -
            graphHighJetPrincipal d y i.succ j.succ *
              graphHighPrincipalInv margin (graphHighJetPrincipal d y 0 0) - if i = j then 1 else 0) := by
    simp only [graphHighJetMetric, Matrix.ofLp_toEuclideanCLM]
    simp [Matrix.col]
  have hP : graphHighJetPrincipal d y i.succ j.succ = graphHighJetPrincipal d y j.succ i.succ := by
    unfold graphHighJetPrincipal
    exact congrArg₂ (· - ·) (mul_comm _ _) (Finset.sum_congr rfl fun k _ ↦ mul_comm _ _)
  rw [h i j, h j i, hP]
  simp only [eq_comm (a := i)]
  ring

variable {G Y : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
  [MeasureSpace G] [BorelSpace G] [Measure.IsAddHaarMeasure (volume : Measure G)]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  [MeasureSpace Y] [BorelSpace Y] [Measure.IsAddHaarMeasure (volume : Measure Y)]
  {p : ℕ} {rate : Angles} {eG : G ≃L[ℝ] Slow} {eW : Y ≃L[ℝ] Wave} {base : Slow → ℝ}
  {L₁ L₂ δ a₁ r R ε w M : ℝ} {P g : ℝ → ℝ} {corr : ℕ → Slow → ℝ} {wave : ℕ → Wave → ℝ}
  {t₀ h₀ b μ q : ℝ} (hq : 0 < q) (hqr : q < r) (hrR : r ≤ R)
  (hA : GraphJoinBaseInputs p rate L₁ L₂ δ R ε base)
  (hData : GraphJoinRealizedTrialData p rate eG eW base L₁ L₂ δ a₁ r R ε w M P g corr wave
    t₀ h₀ b μ) (Rad : ℝ)

/-- (8.13): the limiting symbols of the realized trial satisfy the hypotheses on the symbols of the
transport law, with the radius `r` of the trial. -/
theorem measureTransportSymbols_trial :
    VanishCloseMeasureTransportSymbols (graphJoinTrialSymbols hq hqr hrR hA hData Rad) r := by
  have hsm := contDiff_fixedRows_trial hq hqr hrR hA hData Rad
  have hchart : ContDiff ℝ 8 fun x : WeylPhaseAmbient × Space ↦
      (((0 : ℝ), graphJoinChartPhase x.1, x.2) : ℝ × (TorusPhase × Space)) :=
    contDiff_const.prodMk ((graphJoinChartPhaseCLM.contDiff.comp contDiff_fst).prodMk contDiff_snd)
  have hext (x : WeylPhaseAmbient) (y : Space) (hy : r ≤ ‖y‖) := graphJoinTrialSymbols_exterior hq hqr hrR hA
    hData Rad 0 (graphJoinChartPhase x) (y := y) fun h ↦ (mem_ball_zero_iff.mp h).not_ge hy
  exact
    { frozen := rfl
      metric_symm := fun x y i j ↦ by
        unfold measureTransportMetric
        exact congrArg₂ (· - ·) (graphHighJetMetric_entry_symm _ _ _ _ i j) (by simp only [eq_comm (a := i)])
      drift_smooth := hsm.2.comp hchart
      metric_smooth := hsm.1.comp hchart
      drift_exterior := fun x y hy ↦ (hext x y hy).2
      metric_exterior := fun x y hy ↦ (hext x y hy).1 }

end NLW
