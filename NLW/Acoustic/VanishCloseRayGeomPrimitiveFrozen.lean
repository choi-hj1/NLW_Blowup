module

public import NLW.Acoustic.VanishCloseRayGeomPrimitiveState
public import NLW.Acoustic.VanishCloseRayGeomOuterField
public import NLW.Acoustic.VanishCloseRayGeomSeed

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The function `Z_*` for the frozen symbols of the glued seed

Section 6.4, (2.11), and Section 7.7, the region near the cone. Over a point of the torus the frozen
phase and the function `Z_*` are read in the same time angles.

* `glued_outer_germ`: the outer graph in prescribed angles.
* `frozen_primitive_data`: `RayGeomPrimitiveData` for the glued seed.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "RayT" => TorusRayPhase Space
local notation "Base" => TorusPhase × Space
local notation "Angles" => ℝ × ℝ
local notation "Seed" => Angles × ℝ × Space

/-- Beyond the interface the slice of the glued base in the angles `θ` is the outer graph of the slice
of the profile in the same angles. -/
theorem glued_outer_germ {α L K ε : ℝ} {gb : Space → ℝ} {fb : Angles × Space → ℝ}
    {Gc : Seed → ℝ} (hα : 0 < α) (hL : 0 < L) (hK : 0 < K) (hαLK : α * L * K ≤ 1 / 2)
    (hmatch : ∀ θ' : Angles, ∀ κ ∈ Ioo (K / 2) (2 * K), ∀ y : UnitSphere,
      gb (Real.sinh (radialXi α L κ) • (y : Space)) +
          (α * ε / 2) * fb (θ', Real.sinh (radialXi α L κ) • (y : Space)) =
        radialXi α L κ + α * Gc (θ', κ, (y : Space)))
    (rate θ : Angles) {y : Space} (hy : interiorSimilarityRadius α L K ≤ ‖y‖) :
    graphTrialBallSlowSlice rate θ (graphTrialGluedBase α L K ε gb fb Gc) =ᶠ[𝓝 ((0 : ℝ), y)]
      outerSimilarityGraph α L (rayGeomSlice rate θ Gc) := by
  have hout : interiorSimilarityRadius α L K < ‖y‖ ∨
      (nullPlaneCoords (α * L) 1 ‖y‖).2 ∈ Ioo (K / 2) (2 * K) := by
    rcases hy.lt_or_eq with h | h
    · exact .inl h
    · refine .inr ?_
      have e : (nullPlaneCoords (α * L) 1 ‖y‖).2 = K := by
        rw [← h]
        change (1 - interiorSimilarityRadius α L K) /
          (α * L * (1 + interiorSimilarityRadius α L K)) = K
        rw [interiorSimilarityRadius]
        have hd : (1 + α * L * K : ℝ) ≠ 0 := by positivity
        have hα' := hα.ne'
        have hL' := hL.ne'
        field_simp
        ring_nf
      rw [e]
      exact ⟨by linarith only [hK], by linarith only [hK]⟩
  have hgerm := graphTrialGluedBase_slice_eventuallyEq_outer (a := 0) hα hL hK hαLK rate θ
    hmatch hout
  exact hgerm

section Frozen

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]
  (eG : E ≃L[ℝ] (ℝ × ℝ) × Space) (rate : Angles) {L₁ L₂ : ℝ} (δ : ℝ)
  {margin q r : ℝ} {base : E → ℝ} {corr : ℕ → E → ℝ} (hq : 0 < q) (hqr : q < r)
  (hL₁ : L₁ ≠ 0) (hL₂ : L₂ ≠ 0) {η w₀ : ℝ} (hmar : 0 < margin) (hη : 0 ≤ η)
  (hmη : margin ≤ η ^ 2) (hw₀ : 0 < w₀)
  (hf : ∀ i ∈ insert 0 (Finset.Icc 2 199),
    ContDiff ℝ (2 + 1 : ℕ) (trialGraphCoefficient base corr i))
  (h₁ : ∀ i ∈ insert 0 (Finset.Icc 2 199),
    Periodic (trialGraphCoefficient base corr i) (eG.symm ((L₁, 0), 0)))
  (h₂ : ∀ i ∈ insert 0 (Finset.Icc 2 199),
    Periodic (trialGraphCoefficient base corr i) (eG.symm ((0, L₂), 0)))
  (hgeom : ∀ θ y, y ∈ ball (0 : Space) r →
    (let g := gradient (fun x ↦ (base ∘ eG.symm) (θ, x)) y
     ‖g‖ + η ≤ 1 - ⟪g, y⟫_ℝ) ∧
    w₀ ≤ phaseGraphSlope 1 (graphTrialBallSlowSlice rate θ (base ∘ eG.symm)) (0, y))
  {R : ℝ} {α L K ε : ℝ} {g : ℝ → ℝ} {fb : Angles × Space → ℝ} {Gc : Seed → ℝ}

/-- **The function `Z_*` over the torus** for the frozen symbols of the glued seed. -/
theorem frozen_primitive_data
    (hbase : base ∘ eG.symm = graphTrialGluedBase α L K ε (hyperboloidReferenceHeight g) fb Gc)
    (hmatch : ∀ θ : Angles, ∀ κ ∈ Ioo (K / 2) (2 * K), ∀ y : UnitSphere,
      hyperboloidReferenceHeight g (Real.sinh (radialXi α L κ) • (y : Space)) +
          (α * ε / 2) * fb (θ, Real.sinh (radialXi α L κ) • (y : Space)) =
        radialXi α L κ + α * Gc (θ, κ, (y : Space)))
    (hα : 0 < α) (hL : 0 < L) (hK : 0 < K) (hαLK : α * L * K ≤ 1 / 2) {J ηs C C₁ : ℝ} {Zs : Seed → ℝ}
    (hZ : RayPhasePrimitive J K ε ηs C C₁ L₁ L₂ rate Gc Zs)
    (hcone : ∀ y ∈ closedBall (0 : Space) R, -(1 / 4 : ℝ) < rayGeomKappa α L y) :
    let Ls := graphJoinFrozenSymbols eG rate δ hq hqr hL₁ hL₂ hmar hη hmη hw₀ hf h₁ h₂ hgeom R
    RayGeomPrimitiveData Ls.Ω rate (pathFrozenPhase eG L₁ L₂ base corr)
      (rayGeomPrimitive L₁ L₂ α L K Zs) R α L K Gc Zs := by
  intro Ls
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := Real.two_pi_pos.ne'
  refine ⟨fun p _ y hy ↦ contDiffAt_rayGeomPrimitive hZ hα hL hK.le (by linarith only [hαLK]) p
    (hcone y hy), fun p hp ↦ ?_⟩
  obtain ⟨θ, hθ⟩ := exists_torus_angle (ν := (2 * Real.pi / L₁, 2 * Real.pi / L₂))
    (div_ne_zero hpi hL₁) (div_ne_zero hpi hL₂) hp
  have hΩ : ((2 * Real.pi / L₁ * rate.1, 2 * Real.pi / L₂ * rate.2) : ℝ × ℝ) = Ls.Ω := by
    change _ = graphJoinTorusRate rate L₁ L₂
    unfold graphJoinTorusRate
    exact Prod.ext (by ring) (by ring)
  refine ⟨θ, fun y hy ↦ ?_, fun z ↦ ?_⟩
  · have h := hθ rate (pathFrozenPhase eG L₁ L₂ base corr) (base ∘ eG.symm) fun θ x ↦ by
      change graphJoinTorusPhase eG L₁ L₂ base corr (0, _, x) = _
      rw [graphJoinTorusPhase_sin_cos hL₁ hL₂ h₁ h₂, graph_high_radius_phase_zero]
      rfl
    have hfun : (fun z ↦ pathFrozenPhase eG L₁ L₂ base corr (rayGeomOrbit Ls.Ω p z)) =
        graphTrialBallSlowSlice rate θ (base ∘ eG.symm) := by
      funext z
      have := h z
      rw [hΩ] at this
      exact this
    rw [hfun, hbase]
    exact glued_outer_germ hα hL hK hαLK hmatch rate θ hy
  · have h := hθ rate (rayGeomPrimitive L₁ L₂ α L K Zs) (rayGeomCut α L K Zs)
      (fun θ x ↦ rayGeomPrimitive_sin_cos hZ hL₁ hL₂ θ x) z
    rw [hΩ] at h
    exact h

end Frozen

end NLW
