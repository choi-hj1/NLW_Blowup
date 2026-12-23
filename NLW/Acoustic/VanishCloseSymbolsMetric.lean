module

public import NLW.Acoustic.VanishCloseSymbolsPhase

import NLW.Acoustic.GraphMetricEllipticity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The extended metric and drift of the trial on the slow torus

Sections 8.10 and 8.11.

* `inner_graphHighJetMetric`: the extended metric is the convex combination of the identity and
  the physical spatial matrix with weight the spatial cutoff. Hence it is positive also where
  the cutoff is neither zero nor one. No condition that the cutoff be one on the ball of radius
  `outer + 1` is used; that condition fails for the actual cutoff.
* `graphJoinChartMetric`, `graphJoinChartDrift`: the globally extended metric and drift in the
  coordinates `(√H, torus point, y)`, from the descended phase `graphJoinTorusPhase`.
* `graphJoinChart_eq_exterior`, `contDiff_graphJoinChart`: exterior values and regularity.
-/

public section

noncomputable section

open Function MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace RealInnerProductSpace

namespace NLW

local notation "ST" => ℝ × Space
local notation "PhaseChart" => ℝ × (TorusPhase × Space)

section Pointwise

/-- Where the spatial cutoff vanishes, the extended metric is the identity and the extended
drift is zero. -/
theorem graphHighJet_coefficients_of_cutoff_eq_zero {margin : ℝ} {χ : Space → ℝ}
    (d : ST →L[ℝ] ℝ) {y : Space} (hy : χ y = 0) :
    graphHighJetMetric margin χ d y = ContinuousLinearMap.id ℝ Space ∧
      graphHighJetDrift margin χ d y = 0 := by
  constructor
  · have h : (Matrix.of fun i j : Fin 3 ↦ if i = j then (1 : ℝ) else 0) = 1 := by
      ext i j
      simp [Matrix.one_apply]
    simp only [graphHighJetMetric, hy, zero_mul, add_zero, h, map_one]
    rfl
  · simp only [graphHighJetDrift, hy, zero_mul]
    exact map_zero _

/-- The extended metric is the convex combination of the identity and the physical spatial
matrix, with weight the spatial cutoff. -/
theorem inner_graphHighJetMetric {ψ : ST → ℝ} {z : ST} {margin : ℝ} {χ : Space → ℝ}
    (hψ : DifferentiableAt ℝ ψ z) (hw : phaseGraphSlope 1 ψ z ≠ 0) (hm : 0 < margin)
    (hD : margin ≤ physicalGraphRadicand ψ z) (ζ : Space) :
    ⟪graphHighJetMetric margin χ (fderiv ℝ ψ z) z.2 ζ, ζ⟫_ℝ =
      (1 - χ z.2) * ∑ i, ζ i ^ 2 +
        χ z.2 * ∑ i, ∑ j, graphTrialSpatialMatrix ψ i j z * (ζ i * ζ j) := by
  have hr : 0 < physicalGraphRadicand ψ z := hm.trans_le hD
  have hP : margin ≤ graphHighJetPrincipal (fderiv ℝ ψ z) z.2 0 0 := by
    rwa [graph_high_jet_time_time_eq_radicand hψ hw hr.le]
  have hM (i j : Fin 3) := (graph_high_jet_coefficients_eq hψ hw hr i j).2
  rw [real_inner_comm, graphHighJetMetric, Matrix.inner_toEuclideanCLM]
  change (∑ i : Fin 3, ζ i * ∑ j : Fin 3,
    ((if i = j then 1 else 0) + χ z.2 *
      ((graphHighJetPrincipal (fderiv ℝ ψ z) z.2 i.succ 0 * graphHighPrincipalInv margin
          (graphHighJetPrincipal (fderiv ℝ ψ z) z.2 0 0)) *
        (graphHighJetPrincipal (fderiv ℝ ψ z) z.2 j.succ 0 * graphHighPrincipalInv margin
          (graphHighJetPrincipal (fderiv ℝ ψ z) z.2 0 0)) -
          graphHighJetPrincipal (fderiv ℝ ψ z) z.2 i.succ j.succ * graphHighPrincipalInv margin
            (graphHighJetPrincipal (fderiv ℝ ψ z) z.2 0 0) -
            (if i = j then 1 else 0))) * ζ j) = _
  simp only [graph_high_principal_inv_eq hm hP, ← div_eq_mul_inv, ← hM]
  simp only [Fin.sum_univ_three, Fin.isValue, Fin.reduceEq, ite_true, ite_false]
  ring

/-- Positivity of the extended metric for every value of the cutoff in `[0, 1]`. -/
theorem inner_graphHighJetMetric_pos {ψ : ST → ℝ} {z : ST} {margin : ℝ} {χ : Space → ℝ}
    (hψ : DifferentiableAt ℝ ψ z) (hw : 0 < phaseGraphSlope 1 ψ z) (hm : 0 < margin)
    (hD : margin ≤ physicalGraphRadicand ψ z) (hχ : χ z.2 ∈ Icc (0 : ℝ) 1)
    {ζ : Space} (hζ : ζ ≠ 0) :
    0 < ⟪graphHighJetMetric margin χ (fderiv ℝ ψ z) z.2 ζ, ζ⟫_ℝ := by
  rw [inner_graphHighJetMetric hψ hw.ne' hm hD]
  have hS : 0 < ∑ i, ζ i ^ 2 := by
    rw [← EuclideanSpace.real_norm_sq_eq]
    exact pow_pos (norm_pos_iff.mpr hζ) 2
  let N := ‖gradient (fun u ↦ ψ (z.1, u)) z.2‖
  let ell := phaseGraphSlope 1 ψ z ^ 2 /
    ((1 + ‖z.2‖ * N) ^ 2 * (1 + (‖z.2‖ + 1) * N) ^ 2)
  have hell : 0 < ell := by
    have hN : 0 ≤ N := norm_nonneg _
    dsimp only [ell]
    positivity
  have hQ : ell * ∑ i, ζ i ^ 2 ≤ ∑ i, ∑ j, graphTrialSpatialMatrix ψ i j z * (ζ i * ζ j) :=
    graph_trial_spatial_matrix_elliptic (ψ := ψ) (a := z.1) (y := z.2) hψ (hm.trans_le hD)
      le_rfl le_rfl hw le_rfl (fun i ↦ ζ i)
  have hQ₀ := (mul_pos hell hS).trans_le hQ
  rcases hχ.1.eq_or_lt with h | h
  · rw [← h, sub_zero, one_mul, zero_mul, add_zero]
    exact hS
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hχ.2) hS.le) (mul_pos h hQ₀)

end Pointwise

section Chart

variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
  [MeasureSpace G] [BorelSpace G] [Measure.IsAddHaarMeasure (volume : Measure G)]

/-- The rotation rates of the two circles. -/
@[expose] def graphJoinTorusRate (rate : ℝ × ℝ) (L₁ L₂ : ℝ) : ℝ × ℝ :=
  (2 * Real.pi * rate.1 / L₁, 2 * Real.pi * rate.2 / L₂)

/-- The globally extended metric of the smoothed trial in signed radius, torus and space
coordinates. -/
@[expose] def graphJoinChartMetric (eG : G ≃L[ℝ] (ℝ × ℝ) × Space) (rate : ℝ × ℝ) (L₁ L₂ δ : ℝ)
    (base : G → ℝ) (corr : ℕ → G → ℝ) (margin : ℝ) {q r : ℝ} (hq : 0 < q) (hqr : q < r)
    (x : PhaseChart) : Space →L[ℝ] Space :=
  graphHighJetMetric margin (graphSourceCutoff hq hqr) (graphHighPhaseJet
    (graphJoinTorusPhase eG L₁ L₂ base corr) δ (graphJoinTorusRate rate L₁ L₂) x) x.2.2

/-- The globally extended drift of the smoothed trial in signed radius, torus and space
coordinates. -/
@[expose] def graphJoinChartDrift (eG : G ≃L[ℝ] (ℝ × ℝ) × Space) (rate : ℝ × ℝ) (L₁ L₂ δ : ℝ)
    (base : G → ℝ) (corr : ℕ → G → ℝ) (margin : ℝ) {q r : ℝ} (hq : 0 < q) (hqr : q < r)
    (x : PhaseChart) : Space :=
  graphHighJetDrift margin (graphSourceCutoff hq hqr) (graphHighPhaseJet
    (graphJoinTorusPhase eG L₁ L₂ base corr) δ (graphJoinTorusRate rate L₁ L₂) x) x.2.2

variable {eG : G ≃L[ℝ] (ℝ × ℝ) × Space} {rate : ℝ × ℝ} {L₁ L₂ δ margin q r : ℝ}
  {base : G → ℝ} {corr : ℕ → G → ℝ} {hq : 0 < q} {hqr : q < r}

/-- Outside the outer cutoff radius the chart metric is the identity and the drift vanishes. -/
theorem graphJoinChart_eq_exterior (ρ : ℝ) (p : TorusPhase) {y : Space}
    (hy : y ∉ ball (0 : Space) r) :
    graphJoinChartMetric eG rate L₁ L₂ δ base corr margin hq hqr (ρ, p, y) =
        ContinuousLinearMap.id ℝ Space ∧
      graphJoinChartDrift eG rate L₁ L₂ δ base corr margin hq hqr (ρ, p, y) = 0 :=
  graphHighJet_coefficients_of_cutoff_eq_zero _
    (image_eq_zero_of_notMem_tsupport fun h ↦ hy ((graph_source_cutoff_spec hq hqr).2.2.1 h))

/-- Joint regularity of the chart coefficients, one order below the trial coefficients. -/
theorem contDiff_graphJoinChart {k : ℕ} (hm : 0 < margin)
    (hf : ∀ i ∈ insert 0 (Finset.Icc 2 199),
      ContDiff ℝ (k + 1 : ℕ) (trialGraphCoefficient base corr i))
    (h₁ : ∀ i ∈ insert 0 (Finset.Icc 2 199),
      Periodic (trialGraphCoefficient base corr i) (eG.symm ((L₁, 0), 0)))
    (h₂ : ∀ i ∈ insert 0 (Finset.Icc 2 199),
      Periodic (trialGraphCoefficient base corr i) (eG.symm ((0, L₂), 0))) :
    ContDiff ℝ k (graphJoinChartMetric eG rate L₁ L₂ δ base corr margin hq hqr) ∧
      ContDiff ℝ k (graphJoinChartDrift eG rate L₁ L₂ δ base corr margin hq hqr) := by
  have hF : ContDiff ℝ ((k : ℕ∞ω) + 1) (graphJoinTorusPhase eG L₁ L₂ base corr) := by
    exact_mod_cast contDiff_graphJoinTorusPhase hf h₁ h₂
  have hd := contDiff_graphHighPhaseJet hF δ (graphJoinTorusRate rate L₁ L₂)
  have hk : ((k : ℕ) : ℕ∞ω) ≤ ∞ := by exact_mod_cast le_top
  exact (contDiff_graph_high_jet_coefficients hm hk hd contDiff_snd.snd
    ((graph_source_cutoff_spec hq hqr).1.of_le hk)).symm

end Chart

end NLW
