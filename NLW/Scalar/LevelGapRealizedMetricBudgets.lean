module

public import NLW.Scalar.LevelGapUniformCosts
public import NLW.Acoustic.GraphJoinRealizedEndpoint

import NLW.Acoustic.GraphTrialAllMetricJets
import NLW.Acoustic.GraphTrialUniformMetric
import Mathlib.Data.Matrix.Basis
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # Realized metric slices and uniform Hill budgets for the level-gap rows

Compare (9.2), for Lemma 9.4 (scalar level gap). The Hill cost theorems of `LevelGapUniformCosts`
need, for each metric slice `g = levelScheduleMetric (d h) a`, smoothness, exterior constancy off a
fixed compact set, a fixed ellipticity constant, low jets bounded uniformly, and scaled jets `T₁ ^ j
* T₁ / sqrt H ^ j`. For the actual extended graph metric `d h` of the realized trial (the data of
`exists_forward_blowup_of_periodic_graph_base_punctured`) all of these hold with one family of
constants for all `h ∈ (0, hTrial)` and all nonnegative times: low jets from
`exists_graph_trial_uniform_metric_bounds`, scaled jets from `exists_graph_trial_all_metric_jets`
(built on `exists_graph_global_metric_joint_growth`), exterior constancy from the identity exterior
value of `graphGlobalMatrix`.

Consequently the Hill amplitude envelopes of
`exists_uniform_level_gap_hill_amplitude_bounds` have budgets fixed before `h`.

Not supplied here: the normalized potential moments of `W h`, the Weyl kernel
identifications, and the final assembly of `GapCost`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ContDiff SchwartzMap

namespace NLW

local notation "ST" => ℝ × Space
local notation "Angles" => ℝ × ℝ
local notation "Slow" => Angles × Space
local notation "Wave" => (Angles × ℝ) × Space
local notation "Σ" => (volume + Measure.dirac (0 : Space))

/-- The constant coordinate endomorphisms of the cutoff metric. -/
def levelMetricUnit (i j : Fin 3) : LevelMetric :=
  Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ) (Matrix.single i j 1)

/-- A metric slice is the sum of its entries times the coordinate units. -/
theorem levelScheduleMetric_eq_sum (g : Fin 3 → Fin 3 → ST → ℝ) (a : ℝ) :
    levelScheduleMetric g a = fun x ↦ ∑ i, ∑ j, g i j (a, x) • levelMetricUnit i j := by
  funext x
  rw [levelScheduleMetric, Matrix.matrix_eq_sum_single (Matrix.of fun i j ↦ g i j (a, x))]
  simp only [map_sum, Matrix.of_apply]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [levelMetricUnit, ← map_smul, Matrix.smul_single, smul_eq_mul, mul_one]

/-- Entrywise spatial jet bounds of a metric slice give a bound on the jets of
the endomorphism-valued slice. -/
theorem norm_iteratedFDeriv_levelScheduleMetric_le {g : Fin 3 → Fin 3 → ST → ℝ}
    (hg : ∀ i j, ContDiff ℝ ∞ (g i j)) (a : ℝ) (n : ℕ) (x : Space) {D : ℝ}
    (hD : ∀ i j, ‖iteratedFDeriv ℝ n (fun y ↦ g i j (a, y)) x‖ ≤ D) :
    ‖iteratedFDeriv ℝ n (levelScheduleMetric g a) x‖ ≤
      (∑ i, ∑ j, ‖levelMetricUnit i j‖) * D := by
  have hs (i j : Fin 3) : ContDiff ℝ ∞ (fun y ↦ g i j (a, y)) :=
    (hg i j).comp (contDiff_const.prodMk contDiff_id)
  have ht (i j : Fin 3) : ContDiff ℝ ∞ (fun y ↦ g i j (a, y) • levelMetricUnit i j) :=
    (hs i j).smul_const _
  have hterm (i j : Fin 3) :
      ‖iteratedFDeriv ℝ n (fun y ↦ g i j (a, y) • levelMetricUnit i j) x‖ ≤
        ‖levelMetricUnit i j‖ * D := by
    rw [iteratedFDeriv_smul_const_apply ((hs i j).contDiffAt.of_le (by simp))]
    refine (ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans ?_
    refine mul_le_mul ?_ (hD i j) (norm_nonneg _) (norm_nonneg _)
    rw [ContinuousLinearMap.norm_smulRight_apply]
    exact mul_le_of_le_one_left (norm_nonneg _) ContinuousLinearMap.norm_id_le
  rw [levelScheduleMetric_eq_sum, iteratedFDeriv_fun_sum_apply (fun i _ ↦
    (ContDiff.sum fun j _ ↦ ht i j).contDiffAt.of_le (by simp))]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [iteratedFDeriv_fun_sum_apply (fun j _ ↦ (ht i j).contDiffAt.of_le (by simp)),
    Finset.sum_mul]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ hterm i j)

variable {G Y : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
  [MeasureSpace G] [BorelSpace G] [Measure.IsAddHaarMeasure (volume : Measure G)]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  [MeasureSpace Y] [BorelSpace Y] [Measure.IsAddHaarMeasure (volume : Measure Y)]

/-- Compare (9.2), for Lemma 9.4: the realized metric slices `levelScheduleMetric (d h) a` satisfy
all metric hypotheses of the Hill cost theorems, with a compact set `S`, an exterior point `x₀`, an
ellipticity constant `c`, a low jet bound `T₀` and a scaled jet family `T₁`, all fixed before `h`,
the schedule and the time. -/
theorem exists_graph_join_realized_metric_hill_hypotheses
    {p : ℕ} (rate : Angles) (eG : G ≃L[ℝ] Slow) (eW : Y ≃L[ℝ] Wave)
    (base : Slow → ℝ) {L₁ L₂ δ a₀ r R ε w M t₀ hTrial bTrial μ η : ℝ}
    {P v : ℝ → ℝ} {corr : ℕ → Slow → ℝ} {wave : ℕ → Wave → ℝ}
    (hData : GraphJoinRealizedTrialData p rate eG eW base L₁ L₂ δ a₀ r R ε w M P v corr wave
      t₀ hTrial bTrial μ)
    (hδ : 0 ≤ δ) (hη : 0 < η) (hr : 1 < r) (hw : 0 < w) (hε : 0 < ε) :
    let L := graphTrialBallGraphChart eG
    let Bext := trialBallCoefficientExtension eG 2060 R base
    let Fext := fun i ↦ trialBallCoefficientExtension eG (trialPhaseBallOrder i) R (corr i)
    let ψ (h : ℝ) (q : ST) := graphTrialIndependentSmoothedGraph L Bext Fext
      ((q.1 • rate, acousticScale h δ q.1), q)
    let Rcoeff := r - (r - 1) / 8
    let hrCoeff : 0 < Rcoeff := by dsimp only [Rcoeff]; linarith only [hr]
    let hrCoeffR : Rcoeff < r := by dsimp only [Rcoeff]; linarith only [hr]
    let d := fun h ↦ graphGlobalMatrix t₀ η hrCoeff hrCoeffR (ψ h)
    ∃ (S : Set Space) (x₀ : Space) (c T₀ : ℝ) (T₁ : ℕ → ℝ),
      IsCompact S ∧ x₀ ∉ S ∧ 0 < c ∧ 1 ≤ T₀ ∧ (∀ m, 1 ≤ T₁ m) ∧
      ∀ h ∈ Ioo (0 : ℝ) hTrial, ∀ a, 0 ≤ a →
        ContDiff ℝ ∞ (levelScheduleMetric (d h) a) ∧
        (∀ x ∉ S, levelScheduleMetric (d h) a x = levelScheduleMetric (d h) a x₀) ∧
        (∀ x ξ, c * ‖ξ‖ ^ 2 ≤ levelMetricSq (levelScheduleMetric (d h) a x) ξ) ∧
        (∀ j ≤ 102, ∀ x, ‖iteratedFDeriv ℝ j (levelScheduleMetric (d h) a) x‖ ≤ T₀ ^ j * T₀) ∧
        ∀ m, ∀ j ≤ 2 * (m + 5) + 1, ∀ x,
          ‖iteratedFDeriv ℝ j (levelScheduleMetric (d h) a) x‖ ≤
            T₁ m ^ j * T₁ m / Real.sqrt (sourceScheduleScale h δ a) ^ j := by
  intro L Bext Fext ψ Rcoeff hrCoeff hrCoeffR d
  rcases hData with ⟨_, _, hP₀, hv₀, hP, hv, _, _, hleast, _, _, _, _, _, _, _, _,
    _, _, _, _, hG103, hG103bd, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hrealize⟩
  obtain ⟨c, hc, D, hD, hbound⟩ := exists_graph_trial_uniform_metric_bounds rate L hη hrCoeff
    hrCoeffR (half_pos hw) (half_pos hε) (fun h hh ↦ (hrealize h hh).2.1) hG103 hG103bd
  obtain ⟨Djet, hDjet, hjets⟩ := exists_graph_trial_all_metric_jets rate L hδ hη hrCoeff
    hrCoeffR (half_pos hw) (half_pos hε) (fun h hh ↦ (hrealize h hh).2.1)
    (fun i hi ↦ (hG103 i hi).of_le (by decide))
    (fun i hi j hj ↦ hG103bd i hi j (hj.trans (by decide)))
  let χ := graphSourceCutoff hrCoeff hrCoeffR
  have hspec := graph_source_cutoff_spec hrCoeff hrCoeffR
  let κ := ∑ i, ∑ j, ‖levelMetricUnit i j‖
  have hκ : 0 ≤ κ := Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ norm_nonneg _
  obtain ⟨x₀, hx₀r⟩ := exists_norm_eq Space (zero_le_one.trans hr.le)
  have hx₀ : x₀ ∉ tsupport χ := by
    intro hx
    have hb := hspec.2.2.1 hx
    rw [mem_ball_zero_iff, hx₀r] at hb
    exact lt_irrefl _ hb
  have hD₀ : 0 ≤ D := zero_le_one.trans hD
  have hT₀ : 1 ≤ (1 + κ) * D :=
    hD.trans (le_mul_of_one_le_left hD₀ (by linarith only [hκ]))
  refine ⟨tsupport χ, x₀, c, (1 + κ) * D, Djet, hspec.2.1.isCompact, hx₀, hc, hT₀, hDjet,
    fun h hh a ha ↦ ?_⟩
  obtain ⟨_, _, graph, hrad, hgap, hmin, _, _, _, _, hψ, _⟩ := hrealize h hh
  obtain ⟨-, hg, -, hquad, -, hjoint, -, -⟩ := hbound h hh graph hrad hmin.ge hgap.ge hψ
  obtain ⟨-, hjet⟩ := hjets h hh graph hrad hmin.ge hgap.ge hψ
  change graph.ψ = ψ h at hψ
  rw [hψ] at hg hquad hjoint hjet
  let gm := graphGlobalMatrix t₀ η hrCoeff hrCoeffR (ψ h)
  have hconst (y : Space) (hy : y ∉ tsupport χ) (i j : Fin 3) :
      gm i j (a, y) = if i = j then 1 else 0 :=
    graph_adjoint_extend_eq_const (z := (graphCoefficientTime t₀ η a, y)) hy
  refine ⟨?_, fun x hx ↦ ?_, fun x ξ ↦ ?_, fun j hj x ↦ ?_, fun m j hj x ↦ ?_⟩
  · change ContDiff ℝ ∞ (levelScheduleMetric gm a)
    rw [levelScheduleMetric_eq_sum]
    exact ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦
      ((hg i j).comp (contDiff_const.prodMk contDiff_id)).smul_const _
  · change levelScheduleMetric gm a x = levelScheduleMetric gm a x₀
    simp only [levelScheduleMetric, hconst x hx, hconst x₀ hx₀]
  · change c * ‖ξ‖ ^ 2 ≤ levelMetricSq (levelScheduleMetric gm a x) ξ
    rw [levelScheduleMetric_sq]
    simp only [mul_assoc]
    exact (hquad (a, x) ξ).1
  · change ‖iteratedFDeriv ℝ j (levelScheduleMetric gm a) x‖ ≤ _
    refine (norm_iteratedFDeriv_levelScheduleMetric_le hg a j x (D := D) fun i k ↦
      (norm_iteratedFDeriv_graph_spatial_slice_le (hg i k) a x j).trans
        ((hjoint j hj (a, x)).2 i k)).trans ?_
    calc κ * D ≤ (1 + κ) * D := mul_le_mul_of_nonneg_right (by linarith only) hD₀
      _ ≤ _ := le_mul_of_one_le_left (zero_le_one.trans hT₀) (one_le_pow₀ hT₀)
  · obtain ⟨hJs, hJb⟩ := hjet m a ha
    let jet := fun x (k : Fin 3) ↦ iteratedDeriv (k : ℕ) (fun s ↦ levelScheduleMetric gm s x) a
    let Pr := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ LevelMetric) 0
    have he : levelScheduleMetric gm a = Pr ∘ jet := by
      funext y
      change levelScheduleMetric gm a y = iteratedDeriv 0 (fun t ↦ levelScheduleMetric gm t y) a
      rw [iteratedDeriv_zero]
    have hp : ‖Pr‖ ≤ 1 := by
      apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      intro f
      rw [one_mul]
      exact norm_le_pi_norm f 0
    have hF : ContDiff ℝ ∞ jet := hJs
    change ‖iteratedFDeriv ℝ j (levelScheduleMetric gm a) x‖ ≤ _
    rw [he]
    calc
      _ ≤ ‖Pr‖ * ‖iteratedFDeriv ℝ j jet x‖ :=
        Pr.norm_iteratedFDeriv_comp_left hF.contDiffAt (by simp)
      _ ≤ ‖iteratedFDeriv ℝ j jet x‖ := mul_le_of_le_one_left (norm_nonneg _) hp
      _ ≤ _ := hJb j (by omega) x

/-- Proof of Lemma 9.4 (scalar level gap), realized Hill budgets. For a fixed smooth `π`-periodic
Hill profile `Phill` vanishing above `u` and a moment order `m`, the shift amplitudes built from the
actual metric slices `levelScheduleMetric (d h) a` have envelopes whose low moment is at most `Lh`
and whose high moment is at most `Dh * H⁻¹ ^ (m + 5)`, with `x₀`, `Lh`, `Dh` chosen before `h`, the
schedule, the time and the phase. Unlike the metric-slice theorem, which holds for all nonnegative
times, this statement is restricted to times with `H = sourceScheduleScale h δ a ≤ 1`. These are the
Hill amplitude hypotheses of the uniform cost theorems of `LevelGapUniformCosts`, obtained from
`exists_uniform_level_gap_hill_amplitude_bounds`. -/
theorem exists_graph_join_realized_hill_amplitude_budgets
    {p : ℕ} (rate : Angles) (eG : G ≃L[ℝ] Slow) (eW : Y ≃L[ℝ] Wave)
    (base : Slow → ℝ) {L₁ L₂ δ a₀ r R ε w M t₀ hTrial bTrial μ η : ℝ}
    {P v : ℝ → ℝ} {corr : ℕ → Slow → ℝ} {wave : ℕ → Wave → ℝ}
    (hData : GraphJoinRealizedTrialData p rate eG eW base L₁ L₂ δ a₀ r R ε w M P v corr wave
      t₀ hTrial bTrial μ)
    (hδ : 0 ≤ δ) (hη : 0 < η) (hr : 1 < r) (hw : 0 < w) (hε : 0 < ε)
    {Phill : ℝ × ℝ → ℝ} (hP : ContDiff ℝ ∞ Phill)
    (hper : ∀ s, Function.Periodic (fun θ ↦ Phill (s, θ)) Real.pi)
    {u : ℝ} (hzero : ∀ s > u, ∀ θ, Phill (s, θ) = 0) (m : ℕ) :
    let L := graphTrialBallGraphChart eG
    let Bext := trialBallCoefficientExtension eG 2060 R base
    let Fext := fun i ↦ trialBallCoefficientExtension eG (trialPhaseBallOrder i) R (corr i)
    let ψ (h : ℝ) (q : ST) := graphTrialIndependentSmoothedGraph L Bext Fext
      ((q.1 • rate, acousticScale h δ q.1), q)
    let Rcoeff := r - (r - 1) / 8
    let hrCoeff : 0 < Rcoeff := by dsimp only [Rcoeff]; linarith only [hr]
    let hrCoeffR : Rcoeff < r := by dsimp only [Rcoeff]; linarith only [hr]
    let d := fun h ↦ graphGlobalMatrix t₀ η hrCoeff hrCoeffR (ψ h)
    ∃ (x₀ : Space) (Lh Dh : ℝ), 0 ≤ Lh ∧ 0 ≤ Dh ∧
      ∀ h ∈ Ioo (0 : ℝ) hTrial, ∀ a, 0 ≤ a → sourceScheduleScale h δ a ≤ 1 → ∀ θ : ℝ,
        let H := sourceScheduleScale h δ a
        let f (x ξ : Space) : ℂ :=
          (Phill (levelMetricSq (levelScheduleMetric (d h) a x) (H • ξ), θ) : ℝ)
        let q := levelGapShiftAmplitude f (f x₀)
        ∃ E : Space → ℝ, Measurable E ∧ (∀ z, 0 ≤ E z) ∧
          (∀ z ξ, ‖q z ξ‖ ≤ E z) ∧ (∀ z ξ ζ, ‖q z ξ - q z ζ‖ ≤ H * E z * ‖ξ - ζ‖) ∧
          Integrable (fun z ↦ E z * (1 + ‖z‖) ^ 5) Σ ∧
          (∫ z, E z * (1 + ‖z‖) ^ 5 ∂Σ) ≤ Lh ∧
          Integrable (fun z ↦ E z * (1 + ‖z‖) ^ (2 * m + 5)) Σ ∧
          (∫ z, E z * (1 + ‖z‖) ^ (2 * m + 5) ∂Σ) ≤ Dh * H⁻¹ ^ (m + 5) := by
  intro L Bext Fext ψ Rcoeff hrCoeff hrCoeffR d
  obtain ⟨S, x₀, c, T₀, T₁, hS, hx₀, hc, hT₀, hT₁, hyp⟩ :=
    exists_graph_join_realized_metric_hill_hypotheses rate eG eW base hData hδ hη hr hw hε
  obtain ⟨Lh, Dh, hL, hD, hb⟩ :=
    exists_uniform_level_gap_hill_amplitude_bounds hP hper hzero hc hT₀ (hT₁ m) hS hx₀ m
  refine ⟨x₀, Lh, Dh, hL, hD, fun h hh a ha hH θ ↦ ?_⟩
  obtain ⟨hs, hext, hell, hlo, hhi⟩ := hyp h hh a ha
  exact hb (mul_pos hh.1 (Real.exp_pos _)) hH _ θ hs hext hell
    (fun j hj x ↦ hlo j (hj.trans (by norm_num)) x) (hhi m)

end NLW
