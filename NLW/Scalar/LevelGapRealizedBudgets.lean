module

public import NLW.Scalar.LevelGapRealizedCosts
public import NLW.Scalar.LevelGapUniformCosts
public import NLW.Acoustic.GraphJoinRealizedEndpoint

import NLW.Acoustic.GraphTrialAllMetricJets
import NLW.Acoustic.GraphTrialUniformMetric
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # Realized scaled drift jets and drift budgets for the level-gap rows

Compare (9.2), for Lemma 9.4 (scalar level gap). The uniform cost theorems of `LevelGapUniformCosts`
need, above order three, only *scaled* spatial jets `J n * H ^ (-n / 2)` of the drift slices. For
the actual extended graph drift `B h` of the realized trial (the data of
`exists_forward_blowup_of_periodic_graph_base_punctured`) these follow from the joint growth of the
globally extended coefficients (`exists_graph_global_metric_joint_growth`), with one family of
constants for all `h ∈ (0, hTrial)` and all nonnegative times with `H ≤ 1`.

Together with the common compact support of `LevelGapRealizedCosts` and the
uniform low-order bounds of `exists_graph_trial_uniform_metric_bounds`, this
gives all hypotheses of `exists_uniform_level_gap_drift_moment_constants`, and
hence the drift moment budgets `M₀` and `J (2 * (N + 7))` of the lower-source
and Hill row costs, chosen before `h`, the schedule and the time.

Not supplied here: the Weyl kernels and potential/profile moments for the
metric `d h` and potential `W h`, and the final assembly of `GapCost`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ContDiff FourierTransform InnerProductSpace SchwartzMap

namespace NLW

local notation "ST" => ℝ × Space
local notation "Angles" => ℝ × ℝ
local notation "Slow" => Angles × Space
local notation "Wave" => (Angles × ℝ) × Space
local notation "Sc" => 𝓢(Space, ℂ)

/-- Complexification does not change the norms of the spatial jets. -/
theorem norm_iteratedFDeriv_ofReal_slice_eq {f : Space → ℝ} (hf : ContDiff ℝ ∞ f)
    {b : Space → ℂ} (hb : ∀ y, b y = (f y : ℂ)) (n : ℕ) (x : Space) :
    ‖iteratedFDeriv ℝ n b x‖ = ‖iteratedFDeriv ℝ n f x‖ := by
  have hfun : b = Complex.ofRealLI ∘ f := funext fun y ↦ by rw [hb]; rfl
  rw [hfun, Complex.ofRealLI.norm_iteratedFDeriv_comp_left hf.contDiffAt (by simp)]

/-- A reserve of two derivatives is a gain: for `0 < H ≤ 1` the growth
`(H ^ (-1/2)) ^ (n - 2)` is at most the scaled weight `H ^ (-n/2)`. -/
theorem scale_pow_sub_two_le {H : ℝ} (hH : 0 < H) (hH₁ : H ≤ 1) (n : ℕ) :
    (H ^ (-1 / 2 : ℝ)) ^ (n - 2) ≤ H ^ (-(n : ℝ) / 2) := by
  have h1 : 1 ≤ H ^ (-1 / 2 : ℝ) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hH hH₁ (by norm_num)
  calc (H ^ (-1 / 2 : ℝ)) ^ (n - 2) ≤ (H ^ (-1 / 2 : ℝ)) ^ n :=
        pow_le_pow_right₀ h1 (Nat.sub_le n 2)
    _ = H ^ (-(n : ℝ) / 2) := by
        rw [← Real.rpow_mul_natCast hH.le]
        congr 1
        ring

variable {G Y : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
  [MeasureSpace G] [BorelSpace G] [Measure.IsAddHaarMeasure (volume : Measure G)]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  [MeasureSpace Y] [BorelSpace Y] [Measure.IsAddHaarMeasure (volume : Measure Y)]

/-- Compare (9.2), for Lemma 9.4: the realized drift slices have scaled spatial jets of every order,
`‖Dⁿ_x B h i (a, ·)‖ ≤ J n * H(a) ^ (-n/2)`, with `J` fixed before `h`, the schedule and the time.
-/
theorem exists_graph_join_realized_drift_scaled_jets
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
    let B := fun h i q ↦ graphGlobalDrift t₀ η hrCoeff hrCoeffR (ψ h) q i
    ∃ J : ℕ → ℝ, (∀ n, 0 ≤ J n) ∧ ∀ h ∈ Ioo (0 : ℝ) hTrial,
      (∀ a i, ContDiff ℝ ∞ (fun y ↦ B h i (a, y))) ∧
      ∀ a, 0 ≤ a → sourceScheduleScale h δ a ≤ 1 → ∀ i n x,
        ‖iteratedFDeriv ℝ n (fun y ↦ B h i (a, y)) x‖ ≤
          J n * sourceScheduleScale h δ a ^ (-(n : ℝ) / 2) := by
  intro L Bext Fext ψ Rcoeff hrCoeff hrCoeffR B
  rcases hData with ⟨_, _, hP₀, hv₀, hP, hv, _, _, hleast, _, _, _, _, _, _, _, _,
    _, _, _, _, hG103, hG103bd, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hrealize⟩
  obtain ⟨hψ, hgrowth⟩ := exists_graph_trial_uniform_joint_growth rate δ L 3
    (fun i hi ↦ (hG103 i hi).of_le (by decide))
    (fun i hi j hj ↦ hG103bd i hi j (hj.trans (by decide)))
  let ι := {h : ℝ // h ∈ Ioo (0 : ℝ) hTrial}
  have hreg (h : ι) : ∀ z ∈ Ioi t₀ ×ˢ ball (0 : Space) r,
      w / 2 ≤ phaseGraphSlope 1 (ψ h.1) z ∧ (ε / 2) ^ 2 ≤ physicalGraphRadicand (ψ h.1) z := by
    obtain ⟨_, _, graph, hrad, hgap, hmin, _, _, _, _, hψg, _⟩ := hrealize h.1 h.2
    change graph.ψ = ψ h.1 at hψg
    intro z hz
    rw [← hψg]
    rw [← hrad] at hz
    refine ⟨?_, ?_⟩
    · rw [← hmin]
      exact (graph.slope_bounds z hz).1
    · rw [← hgap]
      exact sq_le_physicalGraphRadicand_of_timelike_gap graph.gap_pos.le
        (graph.spacelike_gap z hz)
  obtain ⟨hs, hb⟩ := exists_graph_global_metric_joint_growth
    (ψ := fun h : ι ↦ ψ h.1) (h := fun h : ι ↦ h.1) (t₀ := t₀)
    hη hrCoeff hrCoeffR (half_pos hw) (pow_pos (half_pos hε) 2) hδ
    (fun h ↦ h.2.1) (fun h ↦ (hrealize h.1 h.2).2.1)
    (fun h ↦ hψ h.1 h.2.1)
    (fun n ↦ by
      obtain ⟨C, hC, hCn⟩ := hgrowth n
      exact ⟨C, hC, fun h a x ha ↦ hCn h.1 h.2.1 a x ((hrealize h.1 h.2).2.1 a ha)⟩)
    (fun h z hz ↦ (hreg h z hz).1) (fun h z hz ↦ (hreg h z hz).2)
  choose J hJ hJb using hb
  refine ⟨J, hJ, fun h hh ↦ ?_⟩
  let k : ι := ⟨h, hh⟩
  have hBs : ContDiff ℝ ∞ (graphGlobalDrift t₀ η hrCoeff hrCoeffR (ψ h)) := (hs k).fst
  refine ⟨fun a i ↦ (EuclideanSpace.proj i : Space →L[ℝ] ℝ).contDiff.comp
    (hBs.comp (contDiff_const.prodMk contDiff_id)), fun a ha hH i n x ↦ ?_⟩
  have hH₀ : 0 < sourceScheduleScale h δ a := mul_pos hh.1 (Real.exp_pos _)
  calc ‖iteratedFDeriv ℝ n (fun y ↦ B h i (a, y)) x‖
      ≤ ‖iteratedFDeriv ℝ n (fun y ↦ graphGlobalDrift t₀ η hrCoeff hrCoeffR (ψ h) (a, y)) x‖ :=
        norm_iteratedFDeriv_graph_drift_component_le hBs a x i n
    _ ≤ ‖iteratedFDeriv ℝ n (graphGlobalDrift t₀ η hrCoeff hrCoeffR (ψ h)) (a, x)‖ :=
        norm_iteratedFDeriv_graph_spatial_slice_le hBs a x n
    _ ≤ ‖iteratedFDeriv ℝ n (fun z : ST ↦ (graphGlobalDrift t₀ η hrCoeff hrCoeffR (ψ h) z,
          levelScheduleMetric (graphGlobalMatrix t₀ η hrCoeff hrCoeffR (ψ h)) z.1 z.2))
          (a, x)‖ := by
        let Pr := ContinuousLinearMap.fst ℝ Space LevelMetric
        exact (Pr.norm_iteratedFDeriv_comp_left (hs k).contDiffAt
          (by simp : (n : ℕ∞ω) ≤ ∞)).trans
          (mul_le_of_le_one_left (norm_nonneg _) (ContinuousLinearMap.norm_fst_le _ _ _))
    _ ≤ J n * (sourceScheduleScale h δ a ^ (-1 / 2 : ℝ)) ^ (n - 2) := hJb n k a x ha
    _ ≤ _ := mul_le_mul_of_nonneg_left (scale_pow_sub_two_le hH₀ hH n) (hJ n)

/-- Compare (9.2), for Lemma 9.4 (scalar level gap), realized drift hypotheses. For the actual
extended graph drift `B h` there are a compact set `K`, a bound `Lb` and a scaled jet family `J`,
all fixed before `h`, the schedule and the time, such that every Schwartz representative of a drift
slice at a time `a ≥ 0` with `H = sourceScheduleScale h δ a ≤ 1` satisfies all hypotheses of
`exists_uniform_level_gap_drift_moment_constants`. -/
theorem exists_graph_join_realized_drift_gap_hypotheses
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
    let B := fun h i q ↦ graphGlobalDrift t₀ η hrCoeff hrCoeffR (ψ h) q i
    ∃ (K : Set Space) (Lb : ℝ) (J : ℕ → ℝ), IsCompact K ∧ 0 ≤ Lb ∧ (∀ n, 0 ≤ J n) ∧
      ∀ h ∈ Ioo (0 : ℝ) hTrial, ∀ a, 0 ≤ a → sourceScheduleScale h δ a ≤ 1 →
      ∀ b : Fin 3 → Sc, (∀ i y, b i y = (B h i (a, y) : ℂ)) →
        (∀ i, tsupport (b i : Space → ℂ) ⊆ K) ∧ (∀ i x, ‖b i x‖ ≤ Lb) ∧
        (∀ i x, ‖iteratedFDeriv ℝ 3 (b i : Space → ℂ) x‖ ≤ Lb) ∧
        ∀ i n x, ‖iteratedFDeriv ℝ n (b i : Space → ℂ) x‖ ≤
          J n * sourceScheduleScale h δ a ^ (-(n : ℝ) / 2) := by
  intro L Bext Fext ψ Rcoeff hrCoeff hrCoeffR B
  obtain ⟨K, _, hK, _, hsupp⟩ :=
    exists_graph_join_realized_drift_uniform_moments rate eG eW base hData hη hr hw hε
  obtain ⟨J, hJ, hjets⟩ :=
    exists_graph_join_realized_drift_scaled_jets rate eG eW base hData hδ hη hr hw hε
  rcases hData with ⟨_, _, hP₀, hv₀, hP, hv, _, _, hleast, _, _, _, _, _, _, _, _,
    _, _, _, _, hG103, hG103bd, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hrealize⟩
  obtain ⟨_, _, D, hD, hbound⟩ := exists_graph_trial_uniform_metric_bounds rate L hη hrCoeff
    hrCoeffR (half_pos hw) (half_pos hε) (fun h hh ↦ (hrealize h hh).2.1) hG103 hG103bd
  refine ⟨K, D, J, hK, zero_le_one.trans hD, hJ, fun h hh a ha hH b hb ↦ ?_⟩
  obtain ⟨_, _, graph, hrad, hgap, hmin, _, _, _, _, hψ, _⟩ := hrealize h hh
  obtain ⟨hBs, -, -, -, -, -, hBslices, -⟩ := hbound h hh graph hrad hmin.ge hgap.ge hψ
  change graph.ψ = ψ h at hψ
  rw [hψ] at hBs hBslices
  obtain ⟨hsmooth, hscaled⟩ := hjets h hh
  have heq (i : Fin 3) (n : ℕ) (x : Space) :=
    norm_iteratedFDeriv_ofReal_slice_eq (hsmooth a i) (hb i) n x
  have hlow (i : Fin 3) (n : ℕ) (hn : n ≤ 102) (x : Space) :
      ‖iteratedFDeriv ℝ n (b i : Space → ℂ) x‖ ≤ D := by
    rw [heq]
    exact (norm_iteratedFDeriv_graph_drift_component_le hBs a x i n).trans (hBslices n hn a x)
  refine ⟨fun i ↦ (hsupp h hh a b hb).1 i, fun i x ↦ ?_, fun i x ↦ hlow i 3 (by norm_num) x,
    fun i n x ↦ ?_⟩
  · simpa only [norm_iteratedFDeriv_zero] using hlow i 0 (Nat.zero_le _) x
  · rw [heq]
    exact hscaled a ha hH i n x

/-- Compare (9.3), for Lemma 9.4 (scalar level gap), realized drift budgets. For the actual extended
graph drift `B h` the conclusion of `exists_uniform_level_gap_drift_moment_constants` holds with one
constant `M` and one family `Dm`, chosen before `h`, the schedule and the time: the first
projected-transport moment is at most `M`, and the moment of order `m + 1` is at most `Dm m * H ^
(-(m + 3)/2)`. With `m = 2 * (N + 7)` this is the drift hypothesis of
`exists_uniform_level_gap_lower_source_slice_cost`.
-/
theorem exists_graph_join_realized_drift_moment_budgets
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
    let B := fun h i q ↦ graphGlobalDrift t₀ η hrCoeff hrCoeffR (ψ h) q i
    ∃ (M₀ : ℝ) (Dm : ℕ → ℝ), 0 ≤ M₀ ∧ (∀ m, 0 ≤ Dm m) ∧
      ∀ h ∈ Ioo (0 : ℝ) hTrial, ∀ a, 0 ≤ a → sourceScheduleScale h δ a ≤ 1 →
      ∀ b : Fin 3 → Sc, (∀ i y, b i y = (B h i (a, y) : ℂ)) →
        (2 * ∫ z, projectedTransportDensity b z * japaneseBracket z) ≤ M₀ ∧
        ∀ m : ℕ, (2 * ∫ z, projectedTransportDensity b z * japaneseBracket z ^ (m + 1)) ≤
          Dm m * sourceScheduleScale h δ a ^ (-(((m + 3 : ℕ) : ℝ) / 2)) := by
  intro L Bext Fext ψ Rcoeff hrCoeff hrCoeffR B
  obtain ⟨K, Lb, J, hK, hLb, hJ, hyp⟩ :=
    exists_graph_join_realized_drift_gap_hypotheses rate eG eW base hData hδ hη hr hw hε
  obtain ⟨M₀, Dm, hM, hDm, hmom⟩ := exists_uniform_level_gap_drift_moment_constants hK hLb hJ
  refine ⟨M₀, Dm, hM, hDm, fun h hh a ha hH b hb ↦ ?_⟩
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hyp h hh a ha hH b hb
  exact hmom (mul_pos hh.1 (Real.exp_pos _)) hH b h₁ h₂ h₃ h₄

end NLW
