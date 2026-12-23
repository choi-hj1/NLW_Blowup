module

public import NLW.Acoustic.BaseFamilyOuterPatches
public import NLW.Acoustic.BaseFamilyOuterPrincipal
import Mathlib.Tactic.Linarith

/-! # Caps and finite nets on the sphere

Section 6.3, the region beyond `s₀`: the comparison uses disks which cover the sphere, and here
their centers form a finite net. This module contains the two elementary facts: a chordal ball of
radius at most `1/8` lies in the cap of tangent radius `1/4`, and for every `ρ > 0` finitely many
chordal balls of radius `ρ` cover the sphere.
-/

public section

noncomputable section

open Metric Set
open scoped InnerProductSpace

namespace NLW

local instance instCompactSpaceUnitSphereBaseFamilyOuterSlabPatches : CompactSpace UnitSphere :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space) 1)

/-- A chordal ball of radius at most `1/8` about a pole lies in the cap of
tangent radius `1/4`. -/
theorem ball_subset_acousticSphericalCap_quarter (pole : UnitSphere) {ρ : ℝ} (hρ : ρ ≤ 1 / 8) :
    Metric.ball pole ρ ⊆ {y : UnitSphere | (y : Space) ∈ acousticSphericalCap pole (1 / 4)} := by
  intro y hy
  have hd : ‖(y : Space) - (pole : Space)‖ < ρ := by
    rw [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm] at hy
    exact hy
  have hy₁ : ‖(y : Space)‖ = 1 := by simp
  have hp₁ : ‖(pole : Space)‖ = 1 := by simp
  have hsq := norm_sub_sq_real (y : Space) (pole : Space)
  rw [hy₁, hp₁, real_inner_comm] at hsq
  have hn := norm_nonneg ((y : Space) - (pole : Space))
  have hd₂ : ‖(y : Space) - (pole : Space)‖ ^ 2 ≤ 1 / 64 := by nlinarith only [hd, hρ, hn]
  have hin : 127 / 128 ≤ ⟪(pole : Space), (y : Space)⟫_ℝ := by nlinarith only [hsq, hd₂]
  change (y : Space) ∈ acousticSphericalCap pole (1 / 4)
  rw [mem_acousticSphericalCap_iff (by norm_num) (by norm_num)]
  refine lt_of_lt_of_le ?_ hin
  rw [Real.sqrt_lt' (by norm_num)]
  norm_num

/-- Section 6.3: a finite net of poles on the sphere, every point within chordal distance `ρ` of one
of them. -/
theorem exists_finite_pole_net {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ n : ℕ, ∃ pole : Fin n → UnitSphere, ∀ y : UnitSphere, ∃ i, y ∈ Metric.ball (pole i) ρ := by
  classical
  obtain ⟨t, -, ht, hcov⟩ :=
    finite_cover_balls_of_compact (isCompact_univ : IsCompact (univ : Set UnitSphere)) hρ
  let s := ht.toFinset
  refine ⟨s.card, fun i ↦ (s.equivFin.symm i : UnitSphere), fun y ↦ ?_⟩
  obtain ⟨p, hp, hy⟩ := mem_iUnion₂.mp (hcov (mem_univ y))
  refine ⟨s.equivFin ⟨p, ht.mem_toFinset.mpr hp⟩, ?_⟩
  simpa using hy

end NLW
