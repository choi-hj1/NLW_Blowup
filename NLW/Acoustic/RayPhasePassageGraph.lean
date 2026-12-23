module

public import NLW.Acoustic.RayPhasePassageMain
public import NLW.Acoustic.RayPhasePassageUnits
public import NLW.Acoustic.FinitePhysicalTensorSolution

import all NLW.Acoustic.FinitePhysicalTensorSolution
import Mathlib.Tactic.Linarith

/-! # The phase bounds of the damped profiles from those of the undamped graph

Theorem 2 and Corollary 6.4, the limit `δ → 0`. The exact undamped outer solution is a function of
the height, the time angles with the period one, and the position. The bounds of the phase are
stated for the time angles of the angular construction, which are `s` times larger, with `s = 2 π`.
The bounds of the undamped graph in these units pass to the damped profiles in the units of the
damping family.
-/

public section

noncomputable section

open Filter Metric Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Profile" => ℝ × ℝ × Space
local notation "Seed" => Angles × ℝ × Space
local notation "P" => AcousticPhysicalSectionPoint

theorem rayPhaseScaleAngles_inv {s : ℝ} (hs : s ≠ 0) (G : Seed → ℝ) :
    rayPhaseScaleAngles s (rayPhaseScaleAngles s⁻¹ G) = G := by
  funext q
  change G (s⁻¹ • (s • q.1), q.2) = G q
  rw [inv_smul_smul₀ hs]

variable {ι : Type*} {J K ε Λ d C c η η' C₁ C₂ L₁ L₂ cap s : ℝ} {rate : Angles}
  {center : ι → Metric.sphere (0 : Space) J} {Zs : Seed → ℝ}

/-- **The passage of the phase bounds from the undamped graph to the damped profiles.** Let `graph`
be a function of the height `κ`, of time angles with the period one, and of the position. Consider
the profile `(θ, κ, y) ↦ graph (κ, s⁻¹ θ, y)` with `s ≠ 0`. Assume for this profile and the velocity
`s • rate`: the bounds `RayPhaseBounds` with constants `C ≥ 1` and `c > 0`, the strict bounds
`-(2 / κ²) < R_κ < -(1 / (2 κ²))` for `2 ≤ κ ≤ K`, and `RayPhasePrimitive` with a function `Zs`, the
periods `s L₁` and `s L₂`, the constants `C₂`, `C₁` and the number `η`. Here `Λ ≥ 1`, `ε > 0` and
`K ≥ 2`. Let the profiles `Gc δ`, `0 ≤ δ ≤ cap`, be `C²` at the points with `-1/4 ≤ κ ≤ K` and unit
direction, and let them converge to `(θ, κ, y) ↦ graph (κ, θ, y)` as `δ → 0` in the sense of
`RayPhaseNear`. Then for every `η' > η` and all `0 ≤ δ ≤ δ₁`, where `δ₁ > 0` depends on all these
data, the profile `Gc δ` with the velocity `rate` satisfies `RayPhaseBounds` with the constants
`2 C` and `c / 2`, and `RayPhasePrimitive` with the periods `L₁`, `L₂`, the constants `C₂`, `C₁ + 1`
and the number `η'`, for the function `Zs` with the time angles multiplied by `s`. -/
theorem exists_rayPhasePassage_of_graph {graph : P → ℝ} (hgp : AcousticPhysicalPeriodic graph)
    {Gc : ℝ → Seed → ℝ} (hs : s ≠ 0)
    (h : RayPhaseBounds J K ε Λ d C c (s • rate) center
      (rayPhaseScaleAngles s⁻¹ fun q ↦ graph (q.2.1, q.1, q.2.2)))
    (hC : 1 ≤ C) (hΛ : 1 ≤ Λ) (hε : 0 < ε) (hc : 0 < c) (hK : 2 ≤ K)
    (hfar : ∀ θ : Angles, ∀ κ ∈ Icc (2 : ℝ) K, ∀ n : UnitSphere,
      let R := phaseGraphRadial (rayGeomSlice (s • rate) θ
        (rayPhaseScaleAngles s⁻¹ fun q ↦ graph (q.2.1, q.1, q.2.2)))
      let q : Profile := (0, κ, (n : Space))
      (-(2 / κ ^ 2) : ℝ) < fderiv ℝ R q (0, 1, 0) ∧ fderiv ℝ R q (0, 1, 0) < -(1 / (2 * κ ^ 2)))
    (hZ : RayPhasePrimitive J K ε η C₂ C₁ (s * L₁) (s * L₂) (s • rate)
      (rayPhaseScaleAngles s⁻¹ fun q ↦ graph (q.2.1, q.1, q.2.2)) Zs)
    (hη : η < η') (hcap : 0 < cap)
    (hreg : ∀ δ ∈ Icc 0 cap, ∀ θ : Angles, ∀ κ ∈ Icc (-(1 / 4 : ℝ)) K, ∀ n : UnitSphere,
      ContDiffAt ℝ 2 (Gc δ) (θ, κ, (n : Space)))
    (hlim : ∀ τ > (0 : ℝ), ∃ δ₀ > (0 : ℝ), ∀ δ ∈ Icc 0 (min δ₀ cap),
      RayPhaseNear K τ (Gc δ) fun q ↦ graph (q.2.1, q.1, q.2.2)) :
    ∃ δ₁ > (0 : ℝ), δ₁ ≤ cap ∧ ∀ δ ∈ Icc 0 δ₁,
      RayPhaseBounds J K ε Λ d (2 * C) (c / 2) rate center (Gc δ) ∧
        RayPhasePrimitive J K ε η' C₂ (C₁ + 1) L₁ L₂ rate (Gc δ) (rayPhaseScaleAngles s Zs) := by
  let G₀ : Seed → ℝ := fun q ↦ graph (q.2.1, q.1, q.2.2)
  have hG₀ : rayPhaseScaleAngles s (rayPhaseScaleAngles s⁻¹ G₀) = G₀ :=
    rayPhaseScaleAngles_inv hs G₀
  have hb : RayPhaseBounds J K ε Λ d C c rate center G₀ := hG₀ ▸ h.scaleAngles
  have hz : RayPhasePrimitive J K ε η C₂ C₁ L₁ L₂ rate G₀ (rayPhaseScaleAngles s Zs) :=
    hG₀ ▸ hZ.scaleAngles
  refine exists_rayPhasePassage hb hC hΛ hε hc hK (fun q ↦ ?_) (fun q ↦ ?_) (fun θ κ hκ n ↦ ?_)
    hz hη hcap hreg hlim
  · have h₁ := acousticPhysicalPeriodic_firstAngle hgp q.2.1 q.1.2 q.2.2 q.1.1
    change graph (q.2.1 + 0, (q.1.1 + 1, q.1.2 + 0), q.2.2 + 0) = graph (q.2.1, q.1, q.2.2)
    rw [add_zero, add_zero, add_zero]
    exact h₁
  · have h₁ := acousticPhysicalPeriodic_secondAngle hgp q.2.1 q.1.1 q.2.2 q.1.2
    change graph (q.2.1 + 0, (q.1.1 + 0, q.1.2 + 1), q.2.2 + 0) = graph (q.2.1, q.1, q.2.2)
    rw [add_zero, add_zero, add_zero]
    exact h₁
  · have h₁ := hfar (s • θ) κ hκ n
    rw [← rayGeomSlice_scaleAngles, hG₀] at h₁
    exact h₁

end NLW
