module

public import NLW.Acoustic.VanishCloseSymbolsMetric
public import NLW.Acoustic.GraphJoinSignedChartTransport

import Mathlib.Tactic.Ring

/-! # The torus coefficients are the physical coefficients of the trial

Sections 8.10 and 8.11.

* `graphJoinChart_eq_physical`: on the late tail, the chart coefficients at the radius `√H` and
  the physical phase are `graphGlobalMatrix` and `graphGlobalDrift` of the realized trial.
* `eventually_graphJoinChart_sub_zero_lt`: as the scale tends to zero, the chart coefficients
  converge to the frozen ones, uniformly over the torus and all of space.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "PhaseChart" => ℝ × (TorusPhase × Space)

variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
  [MeasureSpace G] [BorelSpace G] [Measure.IsAddHaarMeasure (volume : Measure G)]
  {eG : G ≃L[ℝ] (ℝ × ℝ) × Space} {rate : ℝ × ℝ} {L₁ L₂ δ margin q r : ℝ}
  {base : G → ℝ} {corr : ℕ → G → ℝ} {hq : 0 < q} {hqr : q < r}

private theorem chartPhase_rebased (rate : ℝ × ℝ) (L₁ L₂ a : ℝ) :
    graphJoinChartPhase (graphJoinLargeRebasedPhase rate L₁ L₂ 0 a) =
      ((Real.sin (2 * Real.pi / L₁ * (a • rate).1), Real.cos (2 * Real.pi / L₁ * (a • rate).1)),
        (Real.sin (2 * Real.pi / L₂ * (a • rate).2),
          Real.cos (2 * Real.pi / L₂ * (a • rate).2))) := by
  have e (v L : ℝ) : 2 * Real.pi * (a * v / L) = 2 * Real.pi / L * (a * v) := by ring
  simp only [graphJoinChartPhase, graphJoinLargeRebasedPhase, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im, add_zero, e, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]

/-- On the late tail the chart coefficients at the physical scale and phase are the globally
extended coefficients of the realized trial graph. -/
theorem graphJoinChart_eq_physical (hL₁ : L₁ ≠ 0) (hL₂ : L₂ ≠ 0) {h t₀ η : ℝ}
    (hh : 0 < h) (hη : 0 < η) (hm : 0 < margin)
    (hf : ∀ i ∈ insert 0 (Finset.Icc 2 199),
      ContDiff ℝ (1 : ℕ) (trialGraphCoefficient base corr i))
    (h₁ : ∀ i ∈ insert 0 (Finset.Icc 2 199),
      Periodic (trialGraphCoefficient base corr i) (eG.symm ((L₁, 0), 0)))
    (h₂ : ∀ i ∈ insert 0 (Finset.Icc 2 199),
      Periodic (trialGraphCoefficient base corr i) (eG.symm ((0, L₂), 0)))
    {z : ST} (ha : t₀ + 2 * η ≤ z.1) :
    let ψ := fun q : ST ↦ graphTrialIndependentSmoothedGraph (graphTrialBallGraphChart eG)
      base corr ((q.1 • rate, acousticScale h δ q.1), q)
    let x : PhaseChart := (Real.sqrt (acousticScale h δ z.1),
      graphJoinChartPhase (graphJoinLargeRebasedPhase rate L₁ L₂ 0 z.1), z.2)
    (z.2 ∈ ball (0 : Space) r →
      phaseGraphSlope 1 ψ z ≠ 0 ∧ margin ≤ physicalGraphRadicand ψ z) →
    graphJoinChartDrift eG rate L₁ L₂ δ base corr margin hq hqr x =
        graphGlobalDrift t₀ η hq hqr ψ z ∧
      graphJoinChartMetric eG rate L₁ L₂ δ base corr margin hq hqr x =
        Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ)
          (Matrix.of fun i j ↦ graphGlobalMatrix t₀ η hq hqr ψ i j z) := by
  intro ψ x hgeom
  by_cases hy : z.2 ∈ ball (0 : Space) r
  · obtain ⟨hw, hrad⟩ := hgeom hy
    have hF : ContDiff ℝ 1 (graphJoinTorusPhase eG L₁ L₂ base corr) := by
      exact_mod_cast contDiff_graphJoinTorusPhase hf h₁ h₂
    have hd := hasFDerivAt_graph_high_phase_orbit
      (graph_high_scale_derivatives (δ := δ) (α := 1) (a := z.1) hh).2
      (hasDerivAt_graph_join_chart_phase rate L₁ L₂ 0 z.1)
      (hF.differentiable (by simp)
        (Real.sqrt (acousticScale h δ z.1), _, z.2))
    have he : (fun u : ST ↦ graphJoinTorusPhase eG L₁ L₂ base corr
        (Real.sqrt (acousticScale h δ u.1),
          (graphJoinChartPhase ∘ graphJoinLargeRebasedPhase rate L₁ L₂ 0) u.1, u.2)) = ψ := by
      funext u
      rw [comp_apply, chartPhase_rebased, graphJoinTorusPhase_sin_cos hL₁ hL₂ h₁ h₂]
      exact (graph_high_radius_phase_evaluated rate (graphTrialBallGraphChart eG)
        base corr hh u).1
    rw [he] at hd
    have hpos := hm.trans_le hrad
    have hprincipal := graph_high_jet_time_time_eq_radicand hd.differentiableAt hw hpos.le
    have hg := graph_high_jet_coefficients_eq_global hη hq hqr ha hd.differentiableAt hw hpos hm
      (hprincipal.symm ▸ hrad)
    rw [hd.fderiv] at hg
    exact hg
  · have hn : z.2 ∉ tsupport (graphSourceCutoff hq hqr) := fun h ↦
      hy ((graph_source_cutoff_spec hq hqr).2.2.1 h)
    obtain ⟨hB, hb, -⟩ := graph_global_coefficients_eq_exterior (t₀ := t₀) (η := η) hq hqr 0 ψ
      0 0 0 hn
    obtain ⟨hb', hB'⟩ := graphJoinChart_eq_exterior (eG := eG) (rate := rate) (L₁ := L₁)
      (L₂ := L₂) (δ := δ) (margin := margin) (base := base) (corr := corr) (hq := hq)
      (hqr := hqr) x.1 x.2.1 hy
    refine ⟨hB'.trans hB.symm, hb'.trans ?_⟩
    have h : (Matrix.of fun i j : Fin 3 ↦ if i = j then (1 : ℝ) else 0) = 1 := by
      ext i j
      simp [Matrix.one_apply]
    simp only [hb, h, map_one]
    rfl

private theorem eventually_chart_sub_lt {V : Type*} [NormedAddCommGroup V] {f : PhaseChart → V}
    (hf : Continuous f) {ε : ℝ} (hε : 0 < ε) (r : ℝ) :
    ∀ᶠ ρ : ℝ in 𝓝 0, ∀ z ∈ torusPhaseSet ×ˢ closedBall (0 : Space) r,
      ‖f (ρ, z) - f (0, z)‖ < ε := by
  have hK := isCompact_torusPhaseSet.prod (isCompact_closedBall (0 : Space) r)
  refine hK.eventually_forall_of_forall_eventually fun z _ ↦ ?_
  have hc : Continuous fun x : ℝ × (TorusPhase × Space) ↦ ‖f (x.1, x.2) - f (0, x.2)‖ :=
    ((hf.comp (continuous_fst.prodMk continuous_snd)).sub
      (hf.comp (continuous_const.prodMk continuous_snd))).norm
  exact hc.continuousAt.eventually_lt continuousAt_const (by simpa using hε)

/-- The coefficients at small scale are uniformly close to the frozen ones, over the torus and
all of space. -/
theorem eventually_graphJoinChart_sub_zero_lt
    (hb : Continuous (graphJoinChartMetric eG rate L₁ L₂ δ base corr margin hq hqr))
    (hB : Continuous (graphJoinChartDrift eG rate L₁ L₂ δ base corr margin hq hqr))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ H : ℝ in 𝓝 0, ∀ p ∈ torusPhaseSet, ∀ y : Space,
      ‖graphJoinChartMetric eG rate L₁ L₂ δ base corr margin hq hqr (Real.sqrt H, p, y) -
        graphJoinChartMetric eG rate L₁ L₂ δ base corr margin hq hqr (0, p, y)‖ < ε ∧
      ‖graphJoinChartDrift eG rate L₁ L₂ δ base corr margin hq hqr (Real.sqrt H, p, y) -
        graphJoinChartDrift eG rate L₁ L₂ δ base corr margin hq hqr (0, p, y)‖ < ε := by
  have hs : Tendsto Real.sqrt (𝓝 0) (𝓝 0) := by
    simpa only [Real.sqrt_zero] using Real.continuous_sqrt.tendsto (0 : ℝ)
  filter_upwards [hs.eventually (eventually_chart_sub_lt hb hε r),
    hs.eventually (eventually_chart_sub_lt hB hε r)] with H h₁ h₂ p hp y
  by_cases hy : y ∈ ball (0 : Space) r
  · exact ⟨h₁ (p, y) ⟨hp, ball_subset_closedBall hy⟩, h₂ (p, y) ⟨hp, ball_subset_closedBall hy⟩⟩
  · have e (ρ : ℝ) := graphJoinChart_eq_exterior (eG := eG) (rate := rate) (L₁ := L₁)
      (L₂ := L₂) (δ := δ) (margin := margin) (base := base) (corr := corr) (hq := hq)
      (hqr := hqr) ρ p hy
    rw [(e _).1, (e _).2, (e 0).1, (e 0).2, sub_self, sub_self, norm_zero, norm_zero]
    exact ⟨hε, hε⟩

end NLW
