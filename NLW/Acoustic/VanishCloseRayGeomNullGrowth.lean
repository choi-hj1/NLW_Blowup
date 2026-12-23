module

public import NLW.Acoustic.VanishCloseRayGeomNullTrace
public import NLW.Acoustic.VanishCloseHighFacePaths
public import NLW.Acoustic.VanishClosePathEstSymbols

import Mathlib.Tactic.Linarith

/-! # The null-line growth for the frozen symbols of the trial

(7.5), as used in step 3 of the proof of Proposition 8.1: along an arc of (7.2) with control
identically `1` (forward) or `-1` (backward) the logarithm of the magnitude grows from `s` to `t` by
at least `(1 + δ) |t - s| - C`.

* `frozen_nullArc_geometry`: the gap, the slope bounds and the lower bound of the radicand for the
  frozen phase, from the gap and the slope of the base.
* `exists_nullLineGrowth_of_contDiff`: the growth for a frozen phase with three continuous
  derivatives.
* `graphJoinFrozenSymbols_nullLineGrowth`: the growth for `graphJoinFrozenSymbols` on every closed
  ball inside the region where the spatial cutoff is one. No smallness and no property of the seed
  is needed.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "RayT" => TorusRayPhase Space

/-- (7.5): the null-line growth over the closed ball of radius `R` for limiting coefficients which
are the metric and the drift of a frozen phase `f` with rate `L.Ω` and three continuous derivatives.
The gap, the slope bounds and the lower bound of the radicand hold on a larger ball where the
spatial cutoff is one. -/
theorem exists_nullLineGrowth_of_contDiff {R : ℝ} (L : GraphJoinPlateauLimitSymbols R)
    {f : ℝ × (TorusPhase × Space) → ℝ} {δ R₁ η w₀ w₁ margin : ℝ} {χ : Space → ℝ} (hR : R < R₁)
    (hf : ContDiff ℝ ((2 : ℕ∞ω) + 1) f) (hχ : ContDiff ℝ 2 χ)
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
    exists_nullArc_trace hf hχ hη hw₀ hw₁ hm hcutoff hS hgeom
  have hk : L.k = graphHamiltonianK fun p : TorusPhase × Space ↦
      graphHighJetMetric margin χ (graphHighPhaseJet f δ L.Ω (0, p)) p.2 :=
    congrArg graphHamiltonianK (funext hb)
  have hmom : L.mom = graphHamiltonianM fun p : TorusPhase × Space ↦
      graphHighJetDrift margin χ (graphHighPhaseJet f δ L.Ω (0, p)) p.2 :=
    congrArg graphHamiltonianM (funext hB)
  refine ⟨_, vanishCloseNullLineGrowth_of_nullArcs hc₁ hcC fun y s t σ hst hσ hy hpos hac hd ↦ ?_⟩
  have hne (u : ℝ) (hu : u ∈ uIcc s t) : (y u).2.2 ≠ 0 := by
    intro hz
    have h₁ : (0 : ℝ) < ⟪L.b (L.p₀, (y u).1, (y u).2.1) (y u).2.2, (y u).2.2⟫_ℝ :=
      Real.sqrt_pos.mp (hpos u hu)
    rw [hz, inner_zero_right] at h₁
    exact h₁.false
  rw [hk, hmom] at hd
  rw [hk]
  obtain ⟨arc, -⟩ := harc y s t σ hst hσ (fun u hu ↦ ⟨(hy hu).1, (hy hu).2, hne u hu⟩) hac hd
  exact ⟨arc⟩

variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
  [MeasureSpace G] [BorelSpace G] [Measure.IsAddHaarMeasure (volume : Measure G)]
  (eG : G ≃L[ℝ] (ℝ × ℝ) × Space) (rate : ℝ × ℝ) {L₁ L₂ : ℝ} (δ : ℝ)
  {margin q r : ℝ} {base : G → ℝ} {corr : ℕ → G → ℝ} (hq : 0 < q) (hqr : q < r)
  (hL₁ : L₁ ≠ 0) (hL₂ : L₂ ≠ 0) {ε w₀ : ℝ} (hm : 0 < margin) (hε : 0 ≤ ε)
  (hmε : margin ≤ ε ^ 2) (hw₀ : 0 < w₀)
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

include hf h₁ h₂ in
/-- The torus phase has three continuous derivatives. -/
theorem contDiff_three_graphJoinTorusPhase :
    ContDiff ℝ ((2 : ℕ∞ω) + 1) (graphJoinTorusPhase eG L₁ L₂ base corr) := by
  have h : ContDiff ℝ ((2 + 1 : ℕ) : ℕ∞ω) (graphJoinTorusPhase eG L₁ L₂ base corr) :=
    contDiff_graphJoinTorusPhase hf h₁ h₂
  exact_mod_cast h

include hL₁ hL₂ hε hmε hf h₁ h₂ hgeom hqr in
/-- The gap, the slope bounds and the lower bound of the radicand for the frozen phase over the
ball where the spatial cutoff is one, with the jet expressed by the base over a torus angle. -/
theorem frozen_nullArc_jet {p : TorusPhase} (hp : p ∈ torusPhaseSet) :
    ∃ θ : ℝ × ℝ, ∀ y ∈ closedBall (0 : Space) q,
      let F := graphJoinTorusPhase eG L₁ L₂ base corr
      let d := graphHighPhaseJet F δ (graphJoinTorusRate rate L₁ L₂) (0, p, y)
      let g := gradient (fun x ↦ (base ∘ eG.symm) (θ, x)) y
      gradient (fun x ↦ F (0, p, x)) y = g ∧
        1 + d (1, 0) = phaseGraphSlope 1 (graphTrialBallSlowSlice rate θ (base ∘ eG.symm)) (0, y) ∧
        ‖g‖ + ε ≤ 1 - ⟪g, y⟫_ℝ ∧ w₀ ≤ 1 + d (1, 0) ∧
        margin ≤ graphHighJetPrincipal d y 0 0 := by
  have hf₁ : ∀ i ∈ insert 0 (Finset.Icc 2 199),
      ContDiff ℝ (1 : ℕ) (trialGraphCoefficient base corr i) :=
    fun i hi ↦ (hf i hi).of_le (by norm_num)
  obtain ⟨θ, hθ⟩ := exists_graphHighPhaseJet_eq_slice (rate := rate) (δ := δ) hL₁ hL₂ hf₁ h₁ h₂ hp
  refine ⟨θ, fun y hy ↦ ?_⟩
  intro F d g
  have hd : HasFDerivAt (graphTrialBallSlowSlice rate θ (base ∘ eG.symm)) d (0, y) := hθ y
  obtain ⟨hgap, hslope⟩ := hgeom θ y (closedBall_subset_ball hqr hy)
  have hw : 1 + d (1, 0) =
      phaseGraphSlope 1 (graphTrialBallSlowSlice rate θ (base ∘ eG.symm)) (0, y) := by
    rw [phaseGraphSlope, one_mul, hd.fderiv]
  have hg (u : Space) : d (0, u) = ⟪g, u⟫_ℝ := by
    have h := hd.comp y (hasFDerivAt_prodMk_right (𝕜 := ℝ) (0 : ℝ) y)
    have hx : HasFDerivAt (fun x : Space ↦ (base ∘ eG.symm) (θ, x))
        (d.comp (ContinuousLinearMap.inr ℝ ℝ Space)) y := by
      refine h.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ ?_)
      simp only [comp_apply, graphTrialBallSlowSlice, zero_smul, zero_add]
    change _ = ⟪(InnerProductSpace.toDual ℝ Space).symm (fderiv ℝ _ y), u⟫_ℝ
    rw [InnerProductSpace.toDual_symm_apply, hx.fderiv]
    rfl
  have hF : DifferentiableAt ℝ F (0, p, y) :=
    (contDiff_graphJoinTorusPhase hf₁ h₁ h₂).differentiable (by simp) _
  have hgrad : gradient (fun x ↦ F (0, p, x)) y = g := by
    refine ext_inner_right ℝ fun u ↦ ?_
    rw [inner_gradient_left, ← hg]
    have hin : HasFDerivAt (fun x : Space ↦ ((0 : ℝ), p, x))
        ((0 : Space →L[ℝ] ℝ).prod ((0 : Space →L[ℝ] TorusPhase).prod
          (ContinuousLinearMap.id ℝ Space))) y :=
      (hasFDerivAt_const (0 : ℝ) y).prodMk ((hasFDerivAt_const p y).prodMk (hasFDerivAt_id y))
    have h := hF.hasFDerivAt.comp y hin
    change fderiv ℝ (F ∘ fun x : Space ↦ ((0 : ℝ), p, x)) y u = _
    rw [h.fderiv]
    change fderiv ℝ F (0, p, y) (0, 0, u) = fderiv ℝ F (0, p, y)
      (graphHighPhaseTangent δ (graphJoinTorusRate rate L₁ L₂) (0, p, y) (0, u))
    refine congrArg (fderiv ℝ F (0, p, y)) ?_
    change _ = (0 : ℝ) • ((-δ * (0 : ℝ) / 2, torusAngularVelocity (graphJoinTorusRate rate L₁ L₂) p,
      (0 : Space)) : ℝ × (TorusPhase × Space)) + (0, 0, u)
    rw [zero_smul, zero_add]
  have hN : margin ≤ pathJetRadicand g y := by
    have hgap' : ‖g‖ + ε ≤ 1 - ⟪g, y⟫_ℝ := hgap
    have h1 := pow_le_pow_left₀ (add_nonneg (norm_nonneg g) hε) hgap' 2
    have h2 : 0 ≤ ‖g‖ * ε := mul_nonneg (norm_nonneg _) hε
    rw [pathJetRadicand]
    linarith only [h1, h2, hmε]
  refine ⟨hgrad, hw, hgap, hw ▸ hslope, ?_⟩
  rw [graphHighJetPrincipal_time_eq hg]
  exact hN

include hL₁ hL₂ hε hmε hf h₁ h₂ hgeom hqr in
/-- The hypotheses of `exists_nullArc_trace` for the frozen phase. The upper bound of the slope is
a compactness constant. -/
theorem frozen_nullArc_geometry :
    ∃ w₁ : ℝ, 0 < w₁ ∧ ∀ p ∈ torusPhaseSet, ∀ y ∈ ball (0 : Space) q,
      let F := graphJoinTorusPhase eG L₁ L₂ base corr
      let d := graphHighPhaseJet F δ (graphJoinTorusRate rate L₁ L₂) (0, p, y)
      let g := gradient (fun x ↦ F (0, p, x)) y
      ‖g‖ + ε ≤ 1 - ⟪g, y⟫_ℝ ∧ w₀ ≤ 1 + d (1, 0) ∧ 1 + d (1, 0) ≤ w₁ ∧
        margin ≤ graphHighJetPrincipal d y 0 0 := by
  let F := graphJoinTorusPhase eG L₁ L₂ base corr
  let D := fun z : TorusPhase × Space ↦
    graphHighPhaseJet F δ (graphJoinTorusRate rate L₁ L₂) (0, z) (1, 0)
  have hF := contDiff_three_graphJoinTorusPhase eG hf h₁ h₂
  have hD : Continuous D :=
    ((contDiff_graphHighPhaseJet (n := 2) hF δ (graphJoinTorusRate rate L₁ L₂)).continuous.comp
      (continuous_const.prodMk continuous_id)).clm_apply continuous_const
  obtain ⟨M, hM⟩ := (isCompact_torusPhaseSet.prod
    (isCompact_closedBall (0 : Space) q)).exists_bound_of_continuousOn hD.continuousOn
  refine ⟨1 + max M 0, by linarith only [le_max_right M 0], fun p hp y hy ↦ ?_⟩
  obtain ⟨θ, hθ⟩ := frozen_nullArc_jet eG rate δ hqr hL₁ hL₂ hε hmε hf h₁ h₂ hgeom hp
  obtain ⟨hg, -, hgap, hlo, hN⟩ := hθ y (ball_subset_closedBall hy)
  intro F' d g
  refine ⟨?_, hlo, ?_, hN⟩
  · change ‖gradient (fun x ↦ F' (0, p, x)) y‖ + ε ≤ 1 - ⟪gradient (fun x ↦ F' (0, p, x)) y, y⟫_ℝ
    rw [hg]
    exact hgap
  · have h := (le_abs_self _).trans (hM (p, y) ⟨hp, ball_subset_closedBall hy⟩)
    exact (add_le_add_iff_left 1).mpr (h.trans (le_max_left _ _))

/-- The frozen symbols on a smaller ball. -/
theorem graphJoinFrozenSymbols_mono {R R' : ℝ} (h : R ≤ R') :
    (graphJoinFrozenSymbols eG rate δ hq hqr hL₁ hL₂ hm hε hmε hw₀ hf h₁ h₂ hgeom R').mono h =
      graphJoinFrozenSymbols eG rate δ hq hqr hL₁ hL₂ hm hε hmε hw₀ hf h₁ h₂ hgeom R := rfl

/-- (7.5) as used in step 3 of the proof of Proposition 8.1, for the frozen symbols of the joined
graph on every closed ball inside the region where the spatial cutoff is one. This is the field
`null_growth` of `GraphJoinPlateauHighFaceData`; it needs only the regularity, the periods, the gap
and the slope of the base which define the symbols, with a positive gap. -/
theorem graphJoinFrozenSymbols_nullLineGrowth (hε₀ : 0 < ε) {R : ℝ} (hR : R < q) :
    ∃ C, vanishCloseNullLineGrowth
      (graphJoinFrozenSymbols eG rate δ hq hqr hL₁ hL₂ hm hε hmε hw₀ hf h₁ h₂ hgeom R) δ C := by
  obtain ⟨w₁, hw₁, hgeo⟩ := frozen_nullArc_geometry eG rate δ hqr hL₁ hL₂ hε hmε hf h₁ h₂ hgeom
  have hχ := graph_source_cutoff_spec hq hqr
  exact exists_nullLineGrowth_of_contDiff _ hR (contDiff_three_graphJoinTorusPhase eG hf h₁ h₂)
    (hχ.1.of_le (by simp)) hε₀ hw₀ hw₁ hm
    (fun x hx ↦ hχ.2.2.2.2 x (ball_subset_closedBall hx)) hgeo (fun _ ↦ rfl) fun _ ↦ rfl

end NLW
