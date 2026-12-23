module

public import NLW.Acoustic.VanishCloseRayGeomPhase

import Mathlib.Tactic.FieldSimp

/-! # The phase bounds in two units of the time angles

Theorem 2 (Section 6.4). The inward construction uses time angles with the period `2 π` and the
velocity `ε⁻¹ angularTime N`, and the damping family uses time angles with the period `1` and the
velocity `ε⁻¹ Ω`, where `Ω = (2 π)⁻¹ angularTime N`. A profile in one unit gives a profile in the
other unit with the same restriction to every orbit of the time angles. All quantities of the phase
bounds are read on the orbits, so the bounds are the same in the two units.
-/

public section

noncomputable section

open Filter Metric Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Profile" => ℝ × ℝ × Space
local notation "Seed" => Angles × ℝ × Space

/-- The profile `G` with the time angles multiplied by `s`. -/
@[expose] def rayPhaseScaleAngles (s : ℝ) (G : Seed → ℝ) (q : Seed) : ℝ := G (s • q.1, q.2)

variable {ι : Type*} {J K ε Λ d C c η C₁ L₁ L₂ s : ℝ} {rate : Angles}
  {center : ι → Metric.sphere (0 : Space) J} {G Zs : Seed → ℝ}

/-- The restriction of the scaled profile to an orbit is the restriction of the profile to the orbit
with the scaled velocity through the scaled point. -/
theorem rayGeomSlice_scaleAngles (s : ℝ) (rate θ : Angles) (G : Seed → ℝ) :
    rayGeomSlice rate θ (rayPhaseScaleAngles s G) = rayGeomSlice (s • rate) (s • θ) G := by
  funext q
  change G (s • (q.1 • rate + θ), q.2) = G (q.1 • s • rate + s • θ, q.2)
  rw [smul_add, smul_comm]

private theorem contDiffAt_scaleAngles {m : ℕ∞ω} {θ : Angles} {κ : ℝ} {n : UnitSphere}
    (h : ContDiffAt ℝ m G (s • θ, κ, (n : Space))) :
    ContDiffAt ℝ m (rayPhaseScaleAngles s G) (θ, κ, (n : Space)) := by
  have hi : ContDiff ℝ m fun q : Seed ↦ ((s • q.1, q.2) : Seed) :=
    (contDiff_fst.const_smul s).prodMk contDiff_snd
  exact ContDiffAt.comp (g := G) (f := fun q : Seed ↦ ((s • q.1, q.2) : Seed)) (θ, κ, (n : Space)) h
    hi.contDiffAt

/-- The bounds `RayPhaseBounds` for the velocity `s • rate` give the same bounds, with the same
constants, for the velocity `rate` and the profile with the time angles multiplied by `s`. -/
theorem RayPhaseBounds.scaleAngles (h : RayPhaseBounds J K ε Λ d C c (s • rate) center G) :
    RayPhaseBounds J K ε Λ d C c rate center (rayPhaseScaleAngles s G) := by
  refine ⟨fun θ κ hκ n ↦ contDiffAt_scaleAngles (h.regular (s • θ) κ hκ n), fun θ κ hκ n ↦ ?_,
    fun θ κ hκ n y hy hO ↦ ?_, fun θ κ hκ n ↦ ?_, fun θ κ hκ n ↦ ?_⟩
  · rw [rayGeomSlice_scaleAngles]
    exact h.near (s • θ) κ hκ n
  · rw [rayGeomSlice_scaleAngles]
    exact h.near_sign (s • θ) κ hκ n y hy hO
  · rw [rayGeomSlice_scaleAngles]
    exact h.far (s • θ) κ hκ n
  · rw [rayGeomSlice_scaleAngles]
    exact h.slow (s • θ) κ hκ n

/-- The properties `RayPhasePrimitive` for the velocity `s • rate`, with the periods `s L₁` and
`s L₂`, give the same properties, with the same constants, for the velocity `rate`, the periods `L₁`
and `L₂`, and the profile and the function `Zs` with the time angles multiplied by `s`. -/
theorem RayPhasePrimitive.scaleAngles
    (h : RayPhasePrimitive J K ε η C C₁ (s * L₁) (s * L₂) (s • rate) G Zs) :
    RayPhasePrimitive J K ε η C C₁ L₁ L₂ rate (rayPhaseScaleAngles s G)
      (rayPhaseScaleAngles s Zs) := by
  obtain ⟨K', hK', hv⟩ := h.vanish
  refine ⟨fun θ κ hκ n ↦ contDiffAt_scaleAngles (h.regular (s • θ) κ hκ n), fun θ κ hκ n ↦ ?_,
    fun θ κ hκ n ↦ ?_, ⟨K', hK', fun θ κ hκ n ↦ hv (s • θ) κ hκ n⟩, fun θ κ hκ n ↦ ?_,
    fun θ κ hκ n ↦ ?_, fun θ κ hκ n ↦ h.size (s • θ) κ hκ n, fun θ κ hκ n ↦ ?_⟩
  · have h₁ := h.periodic_fst (s • θ) κ hκ n
    have h₂ : s • (θ + (L₁, 0)) = s • θ + (s * L₁, 0) :=
      (smul_add s θ (L₁, 0)).trans (congrArg (s • θ + ·) (Prod.ext rfl (mul_zero s)))
    change Zs (s • (θ + (L₁, 0)), κ, (n : Space)) = Zs (s • θ, κ, (n : Space))
    rw [h₂, h₁]
  · have h₁ := h.periodic_snd (s • θ) κ hκ n
    have h₂ : s • (θ + (0, L₂)) = s • θ + (0, s * L₂) :=
      (smul_add s θ (0, L₂)).trans (congrArg (s • θ + ·) (Prod.ext (mul_zero s) rfl))
    change Zs (s • (θ + (0, L₂)), κ, (n : Space)) = Zs (s • θ, κ, (n : Space))
    rw [h₂, h₁]
  · rw [rayGeomSlice_scaleAngles]
    exact h.defect (s • θ) κ hκ n
  · rw [rayGeomSlice_scaleAngles, rayGeomSlice_scaleAngles]
    exact h.expansion (s • θ) κ hκ n
  · rw [rayGeomSlice_scaleAngles]
    exact h.gradient (s • θ) κ hκ n

end NLW
