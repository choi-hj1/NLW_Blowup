module

public import NLW.Acoustic.VanishCloseHighFacePaths
public import NLW.Acoustic.GraphSignedNullArc

import Mathlib.Tactic.Linarith

/-! # The null-line growth for a smooth frozen graph

(7.5), as used in step 3 of the proof of Proposition 8.1. If the limiting coefficients are the
metric and the drift of a smooth frozen phase on the torus, with the timelike gap and the slope
bounds on a slightly larger ball, then the hypothesis `vanishCloseNullLineGrowth` holds: a path with
a fixed sign is a physical null line, by `graph_high_signed_null_arc`.

The frozen phase is infinitely differentiable here, as in the library theorem. The coefficients of
the realized trial have only the finite regularity recorded in
`GraphJoinRealizedTrialData.contDiff_coefficient`, so this theorem does not apply to them. The
version in finite regularity is `exists_vanishCloseNullLineGrowth_of_graph_two` in
`VanishCloseHighFaceNullTrial`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "RayT" => TorusRayPhase Space

variable {R : ℝ}

/-- A state with positive magnitude has a nonzero covector. -/
theorem GraphJoinPlateauLimitSymbols.covector_ne_zero_of_k_pos (L : GraphJoinPlateauLimitSymbols R)
    {q : RayT} (h : 0 < L.k q) : q.2.2 ≠ 0 := by
  intro hz
  have h₁ : (0 : ℝ) < ⟪L.b (L.p₀, q.1, q.2.1) q.2.2, q.2.2⟫_ℝ := Real.sqrt_pos.mp h
  rw [hz, inner_zero_right] at h₁
  exact h₁.false

/-- (7.5): the null-line growth over the closed ball of radius `R`, for limiting coefficients which
are the metric and the drift of a smooth frozen phase `f` with rate `L.Ω`. The gap, the slope bounds
and the lower bound of the radicand hold on a larger ball where the spatial cutoff is one. -/
theorem exists_vanishCloseNullLineGrowth_of_graph (L : GraphJoinPlateauLimitSymbols R)
    {f : ℝ × (TorusPhase × Space) → ℝ} {δ R₁ η w₀ w₁ margin : ℝ} {χ : Space → ℝ} (hR : R < R₁)
    (hf : ContDiff ℝ ((2 : ℕ∞ω) + 1) f)
    (hf₀ : ContDiff ℝ ∞ (fun p : TorusPhase × Space ↦ f (0, p))) (hχ : ContDiff ℝ ∞ χ)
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
    graph_high_signed_null_arc hf hf₀ hχ hη hw₀ hw₁ hm hcutoff hS hgeom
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

end NLW
