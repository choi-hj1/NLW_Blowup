module

public import NLW.Acoustic.VanishCloseHighFaceCoefficients
public import NLW.Acoustic.VanishCloseLowActualChart
public import NLW.Acoustic.VanishCloseLowActualUniform

import NLW.Acoustic.GraphJoinTransportField
import NLW.Acoustic.VanishCloseFixedRowsConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Members given by the limiting symbols at the radius `√H`

Appendix B.4 and Lemma 8.11. For positive times the metrics and the drifts of the members of the
sequence are the values of the limiting symbols at the radius `√H`, at the phases of the member and
at the position. As the scales tend to zero, the metrics converge to the frozen metric with eight
derivatives, and the metrics and the drifts converge with their first derivatives on every ball of
positions, uniformly for positive times.

* `VanishCloseLowActualSymbolic`: the hypothesis on the members.
* `vanishCloseLowActualMetric_of_symbolic`: convergence of the metrics.
* `eventually_lowActual_coefficients_close`: convergence of the metrics and drifts with one derivative.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "FT" => ℝ × Space
local notation "Mat" => (Space →L[ℝ] Space)
local notation "Metric₃" => (WeylPhaseAmbient × Space → Space →L[ℝ] Space)
local notation "eb" => EuclideanSpace.basisFun (Fin 3) ℝ

/-- The metric of the limiting symbols at the radius zero, as a function on the ambient space of the
phases. -/
@[expose] def vanishCloseLowFrozenMetric {R : ℝ} (L : GraphJoinPlateauLimitSymbols R) : Metric₃ :=
  fun x ↦ L.b (0, (graphJoinChartPhase x.1, x.2))

/-- The coefficients of the members are the values of the symbols at the radius `√H` and at the phases, for
nonnegative times; the scales tend to zero and the phases rotate with the rates of the symbols. The
metric symbol has eight derivatives and is the identity outside the ball of radius `r`. -/
structure VanishCloseLowActualSymbolic {R : ℝ} (L : GraphJoinPlateauLimitSymbols R) (r δ : ℝ)
    (phase : ℕ → ℝ → WeylPhaseAmbient) (H : ℕ → ℝ → ℝ) (A : ℕ → ℝ → Space → Mat)
    (b : ℕ → ℝ → Space → Space) : Prop where
  frozen : L.p₀ = 0
  smooth : ContDiff ℝ 8 L.b
  exterior : ∀ ρ θ y, r ≤ ‖y‖ → L.b (ρ, (θ, y)) = ContinuousLinearMap.id ℝ Space
  metric : ∀ k, ∀ t ≥ 0, ∀ y, A k t y = L.b (√(H k t), (graphJoinChartPhase (phase k t), y))
  drift : ∀ k, ∀ t ≥ 0, ∀ y, b k t y = L.B (√(H k t), (graphJoinChartPhase (phase k t), y))
  phase_mem : ∀ k t, phase k t ∈ weylPhaseTorus
  hasDerivAt_phase : ∀ k t, HasDerivAt (fun t ↦ graphJoinChartPhase (phase k t))
    (torusAngularVelocity L.Ω (graphJoinChartPhase (phase k t))) t
  scale_pos : ∀ k t, 0 < H k t
  hasDerivAt_scale : ∀ k t, HasDerivAt (H k) (-δ * H k t) t
  scale_small : ∀ e > 0, ∀ᶠ k in atTop, ∀ t ≥ 0, H k t ≤ e

variable {R r δ : ℝ} {L : GraphJoinPlateauLimitSymbols R} {phase : ℕ → ℝ → WeylPhaseAmbient}
  {H : ℕ → ℝ → ℝ} {A A' : ℕ → ℝ → Space → Mat} {b : ℕ → ℝ → Space → Space}

/-- The chart of the symbols on the ambient space of the phases. -/
private theorem contDiff_chart {n : ℕ∞ω} : ContDiff ℝ n fun x : ℝ × (WeylPhaseAmbient × Space) ↦
    ((x.1, (graphJoinChartPhase x.2.1, x.2.2)) : ℝ × (TorusPhase × Space)) :=
  contDiff_fst.prodMk ((graphJoinChartPhaseCLM.contDiff.comp contDiff_snd.fst).prodMk contDiff_snd.snd)

/-- The frozen metric has eight derivatives. -/
theorem contDiff_vanishCloseLowFrozenMetric (hL : ContDiff ℝ 8 L.b) :
    ContDiff ℝ 8 (vanishCloseLowFrozenMetric L) :=
  hL.comp (contDiff_const.prodMk ((graphJoinChartPhaseCLM.contDiff.comp contDiff_fst).prodMk contDiff_snd))

/-- The radius `√H` is small together with the scale. -/
theorem VanishCloseLowActualSymbolic.eventually_radius (h : VanishCloseLowActualSymbolic L r δ phase H A b)
    {d : ℝ} (hd : 0 < d) : ∀ᶠ k in atTop, ∀ t ≥ 0, √(H k t) ∈ Icc 0 d := by
  filter_upwards [h.scale_small (d ^ 2) (by positivity)] with k hk t ht
  exact ⟨Real.sqrt_nonneg _, Real.sqrt_le_iff.2 ⟨hd.le, hk t ht⟩⟩

/-- Appendix B.4. The metrics of the members converge to the frozen metric with eight derivatives,
uniformly for nonnegative times. -/
theorem vanishCloseLowActualMetric_of_symbolic (h : VanishCloseLowActualSymbolic L r δ phase H A b)
    {K : Set Space} {y₀ : Space} {κ D outer : ℝ} {Θ : ℕ → ℝ → ℝ}
    (hA : ∀ k, VanishCloseLowActualGeometry K y₀ κ D δ (A k) (A' k) (b k) (H k) (Θ k)) :
    VanishCloseLowActualMetric outer κ D (vanishCloseLowFrozenMetric L) phase A where
  smooth k t := (hA k).metric.smooth t
  measurable k := (hA k).metric.measurable
  elliptic k t y v := (hA k).elliptic t y v
  jets j hj k t y _ := (hA k).metric.jets t j (hj.trans (by norm_num)) y
  close j hj e he := by
    obtain ⟨d, hd, hj'⟩ := (exists_fixedRows_family_jets (k := 8) (h.smooth.comp contDiff_chart) (r := r)
      (c := ContinuousLinearMap.id ℝ Space) fun ρ x y hy ↦ h.exterior ρ _ y hy).2 e he
    filter_upwards [h.eventually_radius hd] with k hk t ht y _
    have hA' : A k t = fun y ↦ L.b (√(H k t), (graphJoinChartPhase (phase k t), y)) :=
      funext fun y ↦ h.metric k t ht y
    have hs (ρ : ℝ) : ContDiffAt ℝ j (fun y ↦ L.b (ρ, (graphJoinChartPhase (phase k t), y))) y :=
      ((h.smooth.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))).of_le
        (by exact_mod_cast hj)).contDiffAt
    have h₁ := hj' _ (hk t ht) _ (h.phase_mem k t) j hj y
    rw [hA']
    refine (congrArg norm ?_).trans_le h₁
    exact (iteratedFDeriv_sub_apply (hs _) (hs 0)).symm

/-- An entry of a linear map as a continuous linear functional. -/
private def entryCLM (i j : Fin 3) : Mat →L[ℝ] ℝ :=
  (innerSL ℝ (eb i)).comp (ContinuousLinearMap.apply ℝ Space (eb j))

/-- The one-jet of the coefficients of a member is the one-jet of the symbols, for positive times. -/
theorem VanishCloseLowActualSymbolic.coeff_eq (h : VanishCloseLowActualSymbolic L r δ phase H A b) (k : ℕ)
    {t : ℝ} (ht : 0 < t) (y : Space) :
    highCoeffAt (lowChartMetric (A k)) (lowChartDrift (b k)) (t, y) =
      highSymbolJet L δ (√(H k t), (graphJoinChartPhase (phase k t), y)) := by
  let ρ := √(H k t)
  let ϑ := graphJoinChartPhase (phase k t)
  let c (z : FT) : ℝ × (TorusPhase × Space) := (√(H k z.1), (graphJoinChartPhase (phase k z.1), z.2))
  let C : FT →L[ℝ] ℝ × (TorusPhase × Space) :=
    ((ContinuousLinearMap.toSpanSingleton ℝ (-(δ / 2) * ρ)).comp (ContinuousLinearMap.fst ℝ ℝ Space)).prod
      (((ContinuousLinearMap.toSpanSingleton ℝ (torusAngularVelocity L.Ω ϑ)).comp
        (ContinuousLinearMap.fst ℝ ℝ Space)).prod (ContinuousLinearMap.snd ℝ ℝ Space))
  have hρ : HasDerivAt (fun t ↦ √(H k t)) (-(δ / 2) * ρ) t := by
    have hp := h.scale_pos k t
    refine ((h.hasDerivAt_scale k t).sqrt hp.ne').congr_deriv ?_
    have hs := Real.sqrt_pos.mpr hp
    have hq := Real.mul_self_sqrt hp.le
    rw [div_eq_iff (by positivity)]
    dsimp only [ρ]
    nth_rewrite 1 [← hq]
    ring
  have hc : HasFDerivAt c C (t, y) :=
    (hρ.hasFDerivAt.comp (t, y) hasFDerivAt_fst).prodMk
      (((h.hasDerivAt_phase k t).hasFDerivAt.comp (t, y) hasFDerivAt_fst).prodMk hasFDerivAt_snd)
  have hC₁ : C (1, 0) = (-(δ / 2) * ρ, (torusAngularVelocity L.Ω ϑ, 0)) := by
    change ((1 : ℝ) • (-(δ / 2) * ρ), ((1 : ℝ) • torusAngularVelocity L.Ω ϑ, (0 : Space))) = _
    rw [one_smul, one_smul]
  have hC₂ (v : Space) : C (0, v) = (0, (0, v)) := by
    change ((0 : ℝ) • (-(δ / 2) * ρ), ((0 : ℝ) • torusAngularVelocity L.Ω ϑ, v)) = _
    rw [zero_smul, zero_smul]
  have hnear : ∀ᶠ z : FT in 𝓝 (t, y), 0 ≤ z.1 :=
    (continuous_fst.continuousAt.eventually (Ioi_mem_nhds ht)).mono fun z hz ↦ le_of_lt hz
  have hbd : HasFDerivAt L.b (fderiv ℝ L.b (c (t, y))) (c (t, y)) :=
    (L.smooth_metric.differentiable (by simp) _).hasFDerivAt
  have hBd : HasFDerivAt L.B (fderiv ℝ L.B (c (t, y))) (c (t, y)) :=
    (L.smooth_drift.differentiable (by simp) _).hasFDerivAt
  have hb (i j : Fin 3) : fderiv ℝ (lowChartMetric (A k) i j) (t, y) =
      (entryCLM i j).comp ((fderiv ℝ L.b (c (t, y))).comp C) :=
    (((entryCLM i j).hasFDerivAt.comp (t, y) (hbd.comp (t, y) hc)).congr_of_eventuallyEq
      (hnear.mono fun z hz ↦ congrArg (highEntry i j) (h.metric k z.1 hz z.2))).fderiv
  have hB : fderiv ℝ (lowChartDrift (b k)) (t, y) = (fderiv ℝ L.B (c (t, y))).comp C :=
    ((hBd.comp (t, y) hc).congr_of_eventuallyEq (hnear.mono fun z hz ↦ h.drift k z.1 hz z.2)).fderiv
  unfold highCoeffAt highSymbolJet
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)))
  · exact funext fun i ↦ funext fun j ↦ congrArg (highEntry i j) (h.metric k t ht.le y)
  · funext l i j
    change fderiv ℝ (lowChartMetric (A k) i j) (t, y) (0, eb l) = _
    rw [hb]
    change highEntry i j (fderiv ℝ L.b (c (t, y)) (C (0, eb l))) = _
    rw [hC₂]
  · funext i j
    change fderiv ℝ (lowChartMetric (A k) i j) (t, y) (1, 0) = _
    rw [hb]
    change highEntry i j (fderiv ℝ L.b (c (t, y)) (C (1, 0))) = _
    rw [hC₁]
  · exact h.drift k t ht.le y
  · funext l
    change fderiv ℝ (lowChartDrift (b k)) (t, y) (0, eb l) = _
    rw [hB]
    change fderiv ℝ L.B (c (t, y)) (C (0, eb l)) = _
    rw [hC₂]

/-- (7.1): the metrics and the drifts of the members converge with their first derivatives to those
of the frozen symbols along the phases, uniformly for positive times and for positions in a ball. -/
theorem eventually_lowActual_coefficients_close (h : VanishCloseLowActualSymbolic L r δ phase H A b)
    (r₀ : ℝ) {e : ℝ} (he : 0 < e) : ∀ᶠ k in atTop, ∀ t > 0, ∀ y ∈ closedBall (0 : Space) r₀,
      ‖highCoeffAt (lowChartMetric (A k)) (lowChartDrift (b k)) (t, y) -
        highSymbolJet L δ (0, (graphJoinChartPhase (phase k t), y))‖ ≤ e := by
  let F : (ℝ × WeylPhaseAmbient) × Space → HighCoeff :=
    fun x ↦ highSymbolJet L δ (x.1.1, (graphJoinChartPhase x.1.2, x.2))
  have hF : Continuous F := (continuous_highSymbolJet L δ).comp (continuous_fst.fst.prodMk
    ((graphJoinChartPhaseCLM.continuous.comp continuous_fst.snd).prodMk continuous_snd))
  obtain ⟨d, hd, hF'⟩ := exists_fixedRows_radius_close hF r₀ he
  filter_upwards [h.eventually_radius hd] with k hk t ht y hy
  rw [h.coeff_eq k ht y]
  exact hF' _ (hk t ht.le) _ (h.phase_mem k t) y hy

end NLW
