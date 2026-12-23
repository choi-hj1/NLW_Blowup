module

public import NLW.Acoustic.TimeLineTubeInputsFurtherNext

/-! # Concrete chart, lift, and regularized-solver ingredients for the time-line setup

Section 5.4, (5.40) and Section 6.5, Theorem 3(ii). Continuing
`NLW.Acoustic.TimeLineTubeInputsFurtherNext`, this module provides:

1. `sFinite_timeLineChartMeasure`: `SFinite` for `timeLineChartMeasure v e r`;
2. `timeLineChartForcingLp` with `norm_timeLineChartForcingLp_le`: the lifted
   forcing and its `L^2` bound;
3. `exists_timeLineChartCompactRegularizedSolver`: the compact-regularized
   source solver `N : ι → S →L[ℝ] S` from `TubeBasicB` and `IsCompactOperator`.

`TubeBasicB` is a hypothesis in 3. This module constructs neither the `TubeBasicB` data nor the
budget estimate.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace Topology

namespace NLW

section ChartAndLift

local notation "I[" n "]" => Metric.ball (0 : ℝ) ((n : ℝ) + 1)

/-- The time-line chart measure `timeLineChartMeasure v e r` is `SFinite`. -/
theorem sFinite_timeLineChartMeasure (v e : ℝ × ℝ) (r : ℝ) :
    SFinite (timeLineChartMeasure v e r) := by
  have : IsLocallyFiniteMeasure (timeLineChartMeasure v e r) := by
    have : IsLocallyFiniteMeasure
        (ENNReal.ofReal |planarDet v e| • (volume : Measure ℝ)) :=
      (volume : Measure ℝ).isLocallyFiniteMeasure_smul ENNReal.ofReal_ne_top
    dsimp only [timeLineChartMeasure]
    infer_instance
  infer_instance

/-- The concrete lifted forcing on `μ₀.prod ν`. -/
noncomputable def timeLineChartForcingLp {v e : ℝ × ℝ} {n : ℕ} {r R : ℝ} (χ : ℝ → ℝ)
    (F : AcousticSegmentJet 40 univ (Metric.ball (0 : Space) R)) :
    Lp ℝ 2 ((volume.restrict (I[n] ×ˢ Metric.ball (0 : Space) R)).prod
      (timeLineChartMeasure v e r)) :=
  timeLineLiftLp _ _ χ
    ((acousticRestrictJet (I := I[n]) Metric.isOpen_ball.measurableSet F)
      (AcousticMultiIndex.zero 40))

/-- Uniform `L^2` norm bound on `timeLineChartForcingLp` when the transverse
cutoff has unit rescaled planar `L^2` norm. -/
theorem norm_timeLineChartForcingLp_le
    {v e : ℝ × ℝ} {n : ℕ} {r R : ℝ} {χ : ℝ → ℝ}
    {F : AcousticSegmentJet 40 univ (Metric.ball (0 : Space) R)}
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (hn : eLpNorm χ 2 (ENNReal.ofReal |planarDet v e| • volume) = 1)
    (hFsLp : MemLp
      ((acousticRestrictJet (I := I[n]) Metric.isOpen_ball.measurableSet F)
        (AcousticMultiIndex.zero 40)) 2
      (volume.restrict (I[n] ×ˢ Metric.ball (0 : Space) R))) :
    ‖timeLineChartForcingLp (v := v) (e := e) (n := n) (r := r) χ F‖ ≤
      ‖hFsLp.toLp ((acousticRestrictJet (I := I[n]) Metric.isOpen_ball.measurableSet F)
        (AcousticMultiIndex.zero 40))‖ :=
  norm_timeLineLiftLp_le_of_timeLineChartCutoff hFsLp hχ hc hn

end ChartAndLift

/-- Section 5.4, (5.40) and Section 6.5, Theorem 3(ii). From `TubeBasicB` on a dense source set and
compact perturbations `P i`, constructs the actual compact-regularized source solver family `N : ι →
S →L[ℝ] S` solving `N i f + P i (G (N i f)) = f` with the uniform bound `‖G (N i f)‖ ≤ (ρ * (32 * (k
+ s) / εB) * σ) * ‖f‖`. -/
theorem exists_timeLineChartCompactRegularizedSolver
    {ι E S H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup S] [NormedSpace ℝ S] [CompleteSpace S]
    [NormedAddCommGroup H]
    {G : S →L[ℝ] E} {P : ι → E →L[ℝ] S} {D : Set S}
    {εB k Cb s ρ σ : ℝ}
    (hD : Dense D) (hP : ∀ i, IsCompactOperator (P i))
    (hB : TubeBasicB H G P D εB k Cb s ρ σ)
    (hεB : 0 < εB) (hk : 0 ≤ k) (hsB : 0 ≤ s) (hρ : 0 < ρ) (hσ : 0 < σ)
    (hks : 0 < k + s) :
    ∃ N : ι → S →L[ℝ] S, (∀ i f, N i f + P i (G (N i f)) = f) ∧
      ∀ i f, ‖G (N i f)‖ ≤ ρ * (32 * (k + s) / εB) * σ * ‖f‖ := by
  let K := ρ * (32 * (k + s) / εB) * σ
  have hK : 0 < K := tubeBasicBConst_pos hεB hρ hσ hks
  have hp : PairedEnergyInequality G P (fun _ u v ↦ ‖u‖ * ‖v‖) (1 / K) 1 :=
    pairedEnergyInequality_of_tubeBasicB hB hD hεB hk hsB hρ.le hK
  obtain ⟨N, heq, hbd⟩ := exists_regularizedSourceSolver_of_pairedEnergyInequality G P hP _ hp
  refine ⟨N, heq, fun i f ↦ ?_⟩
  simpa only [one_div_one_div, K] using hbd i f

end NLW
