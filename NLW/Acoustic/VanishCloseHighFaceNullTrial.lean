module

public import NLW.Acoustic.VanishCloseHighFaceLight
public import NLW.Acoustic.VanishCloseHighFaceNullArc
public import NLW.Acoustic.VanishCloseSymbolsActual
public import NLW.Acoustic.VanishCloseSymbolsLocal

import Mathlib.Tactic.Linarith

/-! # The null-line growth for the realized trial

(7.5), for the graph of the construction, whose frozen coefficients have finitely many derivatives.
The growth is proved under geometric bounds on the graph.

* `exists_vanishCloseNullLineGrowth_of_graph_two`: the growth for a graph with three derivatives.
* `exists_vanishCloseNullLineGrowth_frozen`: the growth for the frozen symbols of the joined graph.
* `exists_vanishCloseNullLineGrowth_trial`: the field `null_growth` of
  `GraphJoinPlateauHighFaceData` for the realized trial.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "RayT" => TorusRayPhase Space

variable {R : ℝ}

/-- (7.5): the null-line growth over the closed ball of radius `R`, for limiting coefficients which
are the metric and the drift of a frozen phase `f` with three derivatives and rate `L.Ω`. The gap,
the slope bounds and the lower bound of the radicand hold on a larger ball where the spatial cutoff
is one. -/
theorem exists_vanishCloseNullLineGrowth_of_graph_two (L : GraphJoinPlateauLimitSymbols R)
    {f : ℝ × (TorusPhase × Space) → ℝ} {δ R₁ η w₀ w₁ margin : ℝ} {χ : Space → ℝ} (hR : R < R₁)
    (hf : ContDiff ℝ ((2 : ℕ∞ω) + 1) f)
    (hχ : ContDiff ℝ 2 χ)
    (hη : 0 < η) (hw₀ : 0 < w₀) (hw₁ : 0 < w₁) (hm : 0 < margin)
    (hcutoff : ∀ x ∈ ball (0 : Space) R₁, χ x = 1)
    (hgeom : ∀ p ∈ torusPhaseSet, ∀ x ∈ ball (0 : Space) R₁,
      let d := graphHighPhaseJet f δ L.Ω (0, p, x)
      let g := gradient (fun x ↦ f (0, p, x)) x
      ‖g‖ + η ≤ 1 - ⟪g, x⟫_ℝ ∧ w₀ ≤ 1 + d (1, 0) ∧ 1 + d (1, 0) ≤ w₁ ∧
        margin ≤ graphHighJetPrincipal d x 0 0)
    (hb : ∀ p : TorusPhase × Space,
      L.b (L.p₀, p) = graphHighJetMetric margin χ (graphHighPhaseJet f δ L.Ω (0, p)) p.2)
    (hB : ∀ p : TorusPhase × Space,
      L.B (L.p₀, p) = graphHighJetDrift margin χ (graphHighPhaseJet f δ L.Ω (0, p)) p.2) :
    ∃ C, vanishCloseNullLineGrowth L δ C := by
  let S : Set RayT :=
    {q | q.1 ∈ torusPhaseSet ∧ q.2.1 ∈ closedBall (0 : Space) R ∧ q.2.2 ≠ 0}
  have hS : ∀ q ∈ S, q.1 ∈ torusPhaseSet ∧ q.2.1 ∈ ball (0 : Space) R₁ ∧ q.2.2 ≠ 0 :=
    fun q hq ↦ ⟨hq.1, closedBall_subset_ball hR hq.2.1, hq.2.2⟩
  obtain ⟨c₁, C₁, hc₁, hcC, harc⟩ :=
    graph_high_signed_null_arc_two hf hχ hη hw₀ hw₁ hm hcutoff hS hgeom
  have hk : L.k = graphHamiltonianK fun p : TorusPhase × Space ↦
      graphHighJetMetric margin χ (graphHighPhaseJet f δ L.Ω (0, p)) p.2 :=
    congrArg graphHamiltonianK (funext hb)
  have hmom : L.mom = graphHamiltonianM fun p : TorusPhase × Space ↦
      graphHighJetDrift margin χ (graphHighPhaseJet f δ L.Ω (0, p)) p.2 :=
    congrArg graphHamiltonianM (funext hB)
  refine ⟨_, vanishCloseNullLineGrowth_of_nullArcs hc₁ hcC fun y s t σ hst hσ hy hpos hac hd ↦ ?_⟩
  rw [hk, hmom] at hd
  rw [hk]
  exact harc y s t σ hst hσ (fun u hu ↦ ⟨(hy hu).1, (hy hu).2,
    L.covector_ne_zero_of_k_pos (hpos u hu)⟩) hac hd

section Frozen

variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
  [MeasureSpace G] [BorelSpace G] [Measure.IsAddHaarMeasure (volume : Measure G)]
  {eG : G ≃L[ℝ] (ℝ × ℝ) × Space} {rate : ℝ × ℝ} {L₁ L₂ δ margin q r : ℝ}
  {base : G → ℝ} {corr : ℕ → G → ℝ}

/-- (7.5): the null-line growth for the frozen symbols of the joined graph, over every closed ball
inside the region where the spatial cutoff is one. The hypotheses are those used to define the
symbols. -/
theorem exists_vanishCloseNullLineGrowth_frozen (hq : 0 < q) (hqr : q < r) (hL₁ : L₁ ≠ 0)
    (hL₂ : L₂ ≠ 0) {ε w₀ : ℝ} (hm : 0 < margin) (hε : 0 < ε) (hmε : margin ≤ ε ^ 2) (hw₀ : 0 < w₀)
    (hf : ∀ i ∈ insert 0 (Finset.Icc 2 199),
      ContDiff ℝ (2 + 1 : ℕ) (trialGraphCoefficient base corr i))
    (h₁ : ∀ i ∈ insert 0 (Finset.Icc 2 199),
      Periodic (trialGraphCoefficient base corr i) (eG.symm ((L₁, 0), 0)))
    (h₂ : ∀ i ∈ insert 0 (Finset.Icc 2 199),
      Periodic (trialGraphCoefficient base corr i) (eG.symm ((0, L₂), 0)))
    (hgeom : ∀ θ y, y ∈ ball (0 : Space) r →
      (let g := gradient (fun x ↦ (base ∘ eG.symm) (θ, x)) y
       ‖g‖ + ε ≤ 1 - ⟪g, y⟫_ℝ) ∧
      w₀ ≤ phaseGraphSlope 1 (graphTrialBallSlowSlice rate θ (base ∘ eG.symm)) (0, y))
    (hR : R < q) :
    ∃ C, vanishCloseNullLineGrowth (graphJoinFrozenSymbols eG rate δ hq hqr hL₁ hL₂ hm hε.le hmε hw₀
      hf h₁ h₂ hgeom R) δ C := by
  let f := graphJoinTorusPhase eG L₁ L₂ base corr
  let Ω := graphJoinTorusRate rate L₁ L₂
  have hF : ContDiff ℝ ((2 : ℕ∞ω) + 1) f := by
    exact_mod_cast contDiff_graphJoinTorusPhase hf h₁ h₂
  have hd : Continuous (graphHighPhaseJet f δ Ω) := (contDiff_graphHighPhaseJet hF δ Ω).continuous
  have hf₁ (i : ℕ) (hi : i ∈ insert 0 (Finset.Icc 2 199)) :
      ContDiff ℝ (1 : ℕ) (trialGraphCoefficient base corr i) := (hf i hi).of_le (by norm_num)
  -- an upper bound of the slope
  have hs : Continuous fun p : TorusPhase × Space ↦ 1 + graphHighPhaseJet f δ Ω (0, p) (1, 0) :=
    continuous_const.add ((hd.comp (continuous_const.prodMk continuous_id)).clm_apply continuous_const)
  obtain ⟨w₁, hw₁⟩ := (isCompact_torusPhaseSet.prod
    (isCompact_closedBall (0 : Space) q)).exists_bound_of_continuousOn hs.continuousOn
  refine exists_vanishCloseNullLineGrowth_of_graph_two _ hR (f := f) (η := ε) (w₀ := w₀)
    (w₁ := max w₁ 1) (margin := margin) (χ := graphSourceCutoff hq hqr) hF
    ((graph_source_cutoff_spec hq hqr).1.of_le (by simp)) hε hw₀
    (zero_lt_one.trans_le (le_max_right _ _)) hm
    (fun x hx ↦ (graph_source_cutoff_spec hq hqr).2.2.2.2 x (ball_subset_closedBall hx)) ?_
    (fun _ ↦ rfl) (fun _ ↦ rfl)
  intro p hp x hx
  obtain ⟨θ, hθ⟩ := exists_graphHighPhaseJet_eq_slice (rate := rate) (δ := δ) hL₁ hL₂ hf₁ h₁ h₂ hp
  obtain ⟨hgap, hslope⟩ := hgeom θ x (ball_subset_ball hqr.le hx)
  have hsl : (fun x ↦ graphTrialBallSlowSlice rate θ (base ∘ eG.symm) (0, x)) =
      fun x ↦ (base ∘ eG.symm) (θ, x) := by
    funext x
    simp only [graphTrialBallSlowSlice, zero_smul, zero_add]
  have hr : ε ^ 2 ≤
      physicalGraphRadicand (graphTrialBallSlowSlice rate θ (base ∘ eG.symm)) (0, x) :=
    sq_le_physicalGraphRadicand_of_timelike_gap hε.le (by simpa only [hsl] using hgap)
  have hgrad : gradient (fun x ↦ f (0, p, x)) x = gradient (fun x ↦ (base ∘ eG.symm) (θ, x)) x := by
    have e₁ : HasFDerivAt (fun x ↦ f (0, p, x)) ((graphHighPhaseJet f δ Ω (0, p, x)).comp
        (ContinuousLinearMap.inr ℝ ℝ Space)) x := by
      have h := (hF.differentiable (by simp) (0, p, x)).hasFDerivAt.comp x
        ((hasFDerivAt_prodMk_right (𝕜 := ℝ) (0 : ℝ) (p, x)).comp x
          (hasFDerivAt_prodMk_right (𝕜 := ℝ) p x))
      refine h.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
      change fderiv ℝ f (0, p, x) (0, 0, v) =
        fderiv ℝ f (0, p, x) ((0 : ℝ) • (-δ * 0 / 2, torusAngularVelocity Ω p, (0 : Space)) + (0, 0, v))
      rw [zero_smul, zero_add]
    have e₂ : HasFDerivAt (fun x ↦ (base ∘ eG.symm) (θ, x)) ((graphHighPhaseJet f δ Ω (0, p, x)).comp
        (ContinuousLinearMap.inr ℝ ℝ Space)) x := by
      rw [← hsl]
      exact (hθ x).comp x (hasFDerivAt_prodMk_right (𝕜 := ℝ) (0 : ℝ) x)
    rw [gradient, gradient, e₁.fderiv, e₂.fderiv]
  have hsv : phaseGraphSlope 1 (graphTrialBallSlowSlice rate θ (base ∘ eG.symm)) (0, x) =
      1 + graphHighPhaseJet f δ Ω (0, p, x) (1, 0) := by
    rw [phaseGraphSlope, (hθ x).fderiv, one_mul]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hgrad]
    exact hgap
  · rw [hsv] at hslope
    exact hslope
  · exact ((le_abs_self _).trans (hw₁ (p, x) ⟨hp, ball_subset_closedBall hx⟩)).trans (le_max_left _ _)
  · have h := graph_high_jet_time_time_eq_radicand (hθ x).differentiableAt (hw₀.trans_le hslope).ne'
      ((sq_nonneg ε).trans hr)
    rw [(hθ x).fderiv] at h
    exact (hmε.trans hr).trans_eq h.symm

end Frozen

section Trial

variable {G Y : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
  [MeasureSpace G] [BorelSpace G] [Measure.IsAddHaarMeasure (volume : Measure G)]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  [MeasureSpace Y] [BorelSpace Y] [Measure.IsAddHaarMeasure (volume : Measure Y)]
  {p : ℕ} {rate : ℝ × ℝ} {eG : G ≃L[ℝ] (ℝ × ℝ) × Space} {eW : Y ≃L[ℝ] ((ℝ × ℝ) × ℝ) × Space}
  {base : (ℝ × ℝ) × Space → ℝ} {L₁ L₂ δ a₀ r R₀ ε w M : ℝ} {P v : ℝ → ℝ}
  {corr : ℕ → (ℝ × ℝ) × Space → ℝ} {wave : ℕ → ((ℝ × ℝ) × ℝ) × Space → ℝ} {t₀ h₀ b μ q : ℝ}

/-- (7.5): the field `null_growth` of `GraphJoinPlateauHighFaceData` for the realized trial. The
growth holds over the closed ball of radius `outer`, for every `outer` less than the radius `q` on
which the spatial cutoff is one. The symbols are the ones of the trial for the radius `outer + 1`,
restricted to the radius `outer` by `.mono`. The hypotheses are the realized trial data and the base
inputs. -/
theorem exists_vanishCloseNullLineGrowth_trial (hq : 0 < q) (hqr : q < r) (hrR : r ≤ R₀)
    (hA : GraphJoinBaseInputs p rate L₁ L₂ δ R₀ ε base)
    (hData : GraphJoinRealizedTrialData p rate eG eW base L₁ L₂ δ a₀ r R₀ ε w M P v corr wave
      t₀ h₀ b μ) {outer : ℝ} (ho : outer < q) :
    ∃ C, vanishCloseNullLineGrowth ((graphJoinTrialSymbols hq hqr hrR hA hData (outer + 1)).mono
      (le_add_of_nonneg_right zero_le_one) : GraphJoinPlateauLimitSymbols outer) δ C := by
  have hf (i : ℕ) (hi : i ∈ insert 0 (Finset.Icc 2 199)) : ContDiff ℝ (2 + 1 : ℕ)
      (trialGraphCoefficient (graphJoinTrialBase eG R₀ base) (graphJoinTrialCorr eG R₀ corr) i) :=
    (hData.contDiff_coefficient i hi).of_le (by norm_num)
  obtain ⟨C, hC⟩ := exists_vanishCloseNullLineGrowth_frozen (δ := δ) hq hqr hA.1.ne' hA.2.1.ne'
    (pow_pos (half_pos hA.2.2.2.2.1) 2) hA.2.2.2.2.1
    (pow_le_pow_left₀ (half_pos hA.2.2.2.2.1).le (half_le_self hA.2.2.2.2.1.le) 2) one_half_pos hf
    (hData.coefficient_periodic (mem_insert _ _))
    (hData.coefficient_periodic (mem_insert_of_mem _ rfl))
    (hA.extension_geometry hData.extension_eqOn hrR) ho
  exact ⟨C, hC⟩

end Trial

end NLW
