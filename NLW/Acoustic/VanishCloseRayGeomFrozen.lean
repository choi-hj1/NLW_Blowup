module

public import NLW.Acoustic.VanishCloseRayGeomFrame
public import NLW.Acoustic.VanishClosePathEstOuter

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The frozen symbols as symbols of a phase

(7.10).

* `graphJoinFrozenSymbols_rayGeomSymbols`: the frozen symbols of the joined graph are the
  acoustic symbols of the frozen phase on the ball where the spatial cutoff is one.
* `RayGeomOuterChart`: along every orbit of the torus rotation the phase is the outer graph of
  a slice of one profile, on the closed region outside the interface.
* `pathFrozenPhase_outerChart`: this holds for the glued base, given the matching identity of the
  background and the seed with the profile.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "Base" => TorusPhase × Space
local notation "Angles" => ℝ × ℝ
local notation "Profile" => ℝ × ℝ × Space

/-- On the outer region the phase is the graph of a profile `Gc` in the time angles, `κ` and the
direction: over each torus point there is one shift `θ` of the angles, for all positions. The
seam `‖y‖ = interiorSimilarityRadius α L K` is included. -/
@[expose] def RayGeomOuterChart (Ω rate : Angles) (f : Base → ℝ) (α L K : ℝ)
    (Gc : Angles × ℝ × Space → ℝ) : Prop :=
  ∀ p ∈ torusPhaseSet, ∃ θ : Angles, ∀ y : Space, interiorSimilarityRadius α L K ≤ ‖y‖ →
    (fun z : ST ↦ f (graphSignedTorusOrbit Ω p z.1, z.2)) =ᶠ[𝓝 (0, y)]
      outerSimilarityGraph α L fun q : Profile ↦ Gc (q.1 • rate + θ, q.2)

section Frozen

variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
  [MeasureSpace G] [BorelSpace G] [Measure.IsAddHaarMeasure (volume : Measure G)]
  (eG : G ≃L[ℝ] (ℝ × ℝ) × Space) (rate : ℝ × ℝ) {L₁ L₂ : ℝ} (δ : ℝ)
  {margin q r : ℝ} {base : G → ℝ} {corr : ℕ → G → ℝ} (hq : 0 < q) (hqr : q < r)
  (hL₁ : L₁ ≠ 0) (hL₂ : L₂ ≠ 0) {ε w₀ : ℝ} (hm : 0 < margin) (hε : 0 < ε)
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
  (R : ℝ)

/-- (7.10): the frozen symbols are the acoustic symbols of the frozen phase. -/
theorem graphJoinFrozenSymbols_rayGeomSymbols :
    RayGeomSymbols
      (graphJoinFrozenSymbols eG rate δ hq hqr hL₁ hL₂ hm hε.le hmε hw₀ hf h₁ h₂ hgeom R)
      (pathFrozenPhase eG L₁ L₂ base corr) q := by
  set L := graphJoinFrozenSymbols eG rate δ hq hqr hL₁ hL₂ hm hε.le hmε hw₀ hf h₁ h₂ hgeom R
  have key (p : TorusPhase) (hp : p ∈ torusPhaseSet) (y : Space)
      (hy : y ∈ closedBall (0 : Space) q) :
      let w := rayGeomSlope L.Ω (pathFrozenPhase eG L₁ L₂ base corr) (p, y)
      let g := rayGeomJet (pathFrozenPhase eG L₁ L₂ base corr) (p, y)
      ‖g‖ + ε ≤ 1 - ⟪g, y⟫_ℝ ∧ 0 < w ∧ L.B (L.p₀, p, y) = pathJetDrift w g y ∧
        ∀ ζ, L.b (L.p₀, p, y) ζ = pathJetMetric w g y ζ := by
    intro w g
    obtain ⟨θ, h⟩ := graphJoinFrozenSymbols_exists_jet eG rate δ hq hqr hL₁ hL₂ hm hε.le hmε hw₀
      hf h₁ h₂ hgeom R hp
    obtain ⟨hgap, -, hw, hB, hb, ht, hx⟩ := h y hy
    have eg : g = gradient (fun x ↦ (base ∘ eG.symm) (θ, x)) y := by
      refine ext_inner_right ℝ fun u ↦ ?_
      rw [inner_rayGeomJet]
      exact hx u
    have ew : w = phaseGraphSlope 1 (graphTrialBallSlowSlice rate θ (base ∘ eG.symm)) (0, y) := by
      have h0 := ht 0
      rw [inner_zero_right, add_zero] at h0
      change 1 + fderiv ℝ (pathFrozenPhase eG L₁ L₂ base corr) (p, y)
        (torusAngularVelocity L.Ω p, 0) = _
      rw [h0]
      ring
    rw [← ew] at hw hB hb
    rw [← eg] at hgap hB hb
    exact ⟨hgap, hw₀.trans_le hw, hB, hb⟩
  exact
    { smooth := contDiff_pathFrozenPhase eG hf h₁ h₂
      slope_pos := fun p hp y hy ↦ (key p hp y hy).2.1
      cone := fun p hp y hy ↦ by
        have h := (key p hp y hy).1
        linarith only [h, hε]
      drift := fun p hp y hy ↦ (key p hp y hy).2.2.1
      metric := fun p hp y hy ↦ (key p hp y hy).2.2.2 }

include hL₁ hL₂ h₁ h₂ in
/-- The frozen phase along an orbit is a slice of the base. -/
theorem pathFrozenPhase_orbit {p : TorusPhase} (hp : p ∈ torusPhaseSet) :
    ∃ θ : ℝ × ℝ, ∀ z : ST, pathFrozenPhase eG L₁ L₂ base corr
      (graphSignedTorusOrbit (graphJoinTorusRate rate L₁ L₂) p z.1, z.2) =
        graphTrialBallSlowSlice rate θ (base ∘ eG.symm) z := by
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := (mul_pos two_pos Real.pi_pos).ne'
  obtain ⟨θ, hθ⟩ := graph_frozen_base_centered_orbit
    (F := graphJoinTorusPhase eG L₁ L₂ base corr) (base := base ∘ eG.symm) (rate := rate)
    (ν := (2 * Real.pi / L₁, 2 * Real.pi / L₂)) (div_ne_zero hpi hL₁) (div_ne_zero hpi hL₂)
    (fun θ x ↦ by
      rw [graphJoinTorusPhase_sin_cos hL₁ hL₂ h₁ h₂, graph_high_radius_phase_zero]
      rfl) p hp
  have hΩ : ((2 * Real.pi / L₁ * rate.1, 2 * Real.pi / L₂ * rate.2) : ℝ × ℝ) =
      graphJoinTorusRate rate L₁ L₂ := by
    unfold graphJoinTorusRate
    exact Prod.ext (by ring) (by ring)
  refine ⟨θ, fun z ↦ ?_⟩
  rw [← hΩ]
  exact hθ z

include hL₁ hL₂ h₁ h₂ in
/-- The frozen phase of the glued base has the outer profile of the seed as outer chart. -/
theorem pathFrozenPhase_outerChart {α L K η : ℝ} {gb : Space → ℝ} {fb : Angles × Space → ℝ}
    {Gc : Angles × ℝ × Space → ℝ}
    (hbase : base ∘ eG.symm = graphTrialGluedBase α L K η gb fb Gc)
    (hα : 0 < α) (hL : 0 < L) (hαLK : α * L * K ≤ 1 / 2) (hK : 0 < K)
    (hmatch : ∀ θ' : Angles, ∀ κ ∈ Ioo (K / 2) (2 * K), ∀ y : UnitSphere,
      gb (Real.sinh (radialXi α L κ) • (y : Space)) +
          (α * η / 2) * fb (θ', Real.sinh (radialXi α L κ) • (y : Space)) =
        radialXi α L κ + α * Gc (θ', κ, (y : Space))) :
    RayGeomOuterChart (graphJoinTorusRate rate L₁ L₂) rate (pathFrozenPhase eG L₁ L₂ base corr)
      α L K Gc := by
  intro p hp
  obtain ⟨θ, hθ⟩ := pathFrozenPhase_orbit eG rate hL₁ hL₂ h₁ h₂ hp
  refine ⟨θ, fun y hy ↦ ?_⟩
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
  rw [← hbase] at hgerm
  have hfun : (fun z : ST ↦ pathFrozenPhase eG L₁ L₂ base corr
      (graphSignedTorusOrbit (graphJoinTorusRate rate L₁ L₂) p z.1, z.2)) =
        graphTrialBallSlowSlice rate θ (base ∘ eG.symm) := funext hθ
  rw [hfun]
  exact hgerm

end Frozen

end NLW
