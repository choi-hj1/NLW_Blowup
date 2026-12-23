module

public import NLW.Cauchy.Sphere

import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Chords and arcs on the unit sphere -/

public section

open scoped InnerProductSpace

namespace NLW

/-- The angle subtended by a chord of the unit sphere. -/
@[expose] noncomputable def sphericalArc (u v : UnitSphere) : ℝ :=
  Real.arccos ⟪(u : Space), (v : Space)⟫_ℝ

theorem sphericalArc_nonneg (u v : UnitSphere) : 0 ≤ sphericalArc u v :=
  Real.arccos_nonneg _

theorem sphericalArc_le_pi (u v : UnitSphere) : sphericalArc u v ≤ Real.pi :=
  Real.arccos_le_pi _

/-- The chord length is twice the sine of half the spherical arc. -/
theorem dist_eq_two_mul_sin_sphericalArc (u v : UnitSphere) :
    dist u v = 2 * Real.sin (sphericalArc u v / 2) := by
  have hu : ‖(u : Space)‖ = 1 := mem_sphere_zero_iff_norm.mp u.property
  have hv : ‖(v : Space)‖ = 1 := mem_sphere_zero_iff_norm.mp v.property
  have hinner := abs_real_inner_le_norm (u : Space) (v : Space)
  rw [hu, hv, one_mul] at hinner
  have hcos : Real.cos (sphericalArc u v) = ⟪(u : Space), (v : Space)⟫_ℝ :=
    Real.cos_arccos (abs_le.mp hinner).1 (abs_le.mp hinner).2
  rw [show sphericalArc u v = 2 * (sphericalArc u v / 2) by ring,
    Real.cos_two_mul_eq_one_sub] at hcos
  have hs : 0 ≤ Real.sin (sphericalArc u v / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith only [sphericalArc_nonneg u v])
      (by linarith only [sphericalArc_le_pi u v, Real.pi_pos])
  have hsq : dist u v ^ 2 = (2 * Real.sin (sphericalArc u v / 2)) ^ 2 := by
    change dist (u : Space) (v : Space) ^ 2 = _
    rw [dist_eq_norm, norm_sub_sq_real, hu, hv]
    linarith only [hcos]
  exact (sq_eq_sq₀ dist_nonneg (mul_nonneg zero_le_two hs)).mp hsq

private theorem dist_lt_of_sphericalArc_lt {u v w z : UnitSphere}
    (h : sphericalArc u v < sphericalArc w z) : dist u v < dist w z := by
  rw [dist_eq_two_mul_sin_sphericalArc, dist_eq_two_mul_sin_sphericalArc]
  apply mul_lt_mul_of_pos_left _ zero_lt_two
  exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith only [sphericalArc_nonneg u v, Real.pi_pos])
    (by linarith only [sphericalArc_le_pi w z]) (by linarith only [h])

/-- Chords and arcs give the same order comparison, including endpoints. -/
theorem sphericalArc_le_iff_dist_le {u v w z : UnitSphere} :
    sphericalArc u v ≤ sphericalArc w z ↔ dist u v ≤ dist w z := by
  constructor
  · intro h
    rcases lt_or_eq_of_le h with h | h
    · exact (dist_lt_of_sphericalArc_lt h).le
    · rw [dist_eq_two_mul_sin_sphericalArc, dist_eq_two_mul_sin_sphericalArc, h]
  · intro h
    exact le_of_not_gt fun hlt => h.not_gt (dist_lt_of_sphericalArc_lt hlt)

/-- Chords and arcs have the same strict comparisons. -/
theorem sphericalArc_lt_iff_dist_lt {u v w z : UnitSphere} :
    sphericalArc u v < sphericalArc w z ↔ dist u v < dist w z := by
  rw [← not_le, ← not_le, sphericalArc_le_iff_dist_le]

/-- The chord comparison preserves ties exactly. -/
theorem sphericalArc_eq_iff_dist_eq {u v w z : UnitSphere} :
    sphericalArc u v = sphericalArc w z ↔ dist u v = dist w z := by
  rw [le_antisymm_iff, le_antisymm_iff, sphericalArc_le_iff_dist_le, sphericalArc_le_iff_dist_le]

/-- Chord length is bounded above by arc length. -/
theorem dist_le_sphericalArc (u v : UnitSphere) : dist u v ≤ sphericalArc u v := by
  rw [dist_eq_two_mul_sin_sphericalArc]
  have hs := Real.sin_le (show 0 ≤ sphericalArc u v / 2 by linarith only [sphericalArc_nonneg u v])
  linarith only [hs]

/-- Arc length is at most `π / 2` times chord length. -/
theorem sphericalArc_le_pi_div_two_mul_dist (u v : UnitSphere) :
    sphericalArc u v ≤ (Real.pi / 2) * dist u v := by
  have hs := Real.mul_le_sin (show 0 ≤ sphericalArc u v / 2 by linarith only [sphericalArc_nonneg u v])
    (show sphericalArc u v / 2 ≤ Real.pi / 2 by linarith only [sphericalArc_le_pi u v])
  rw [dist_eq_two_mul_sin_sphericalArc]
  calc
    sphericalArc u v = Real.pi * (2 / Real.pi * (sphericalArc u v / 2)) := by
      rw [← mul_assoc, mul_div_cancel₀ _ Real.pi_ne_zero, two_mul, add_halves]
    _ ≤ Real.pi * Real.sin (sphericalArc u v / 2) :=
      mul_le_mul_of_nonneg_left hs Real.pi_pos.le
    _ = _ := by ring

/-- The arc exceeds the chord by a nonnegative quantity of cubic order. -/
theorem sphericalArc_sub_dist_le_cubic (u v : UnitSphere) :
    0 ≤ sphericalArc u v - dist u v ∧
      sphericalArc u v - dist u v ≤ (Real.pi / 2) ^ 3 / 24 * dist u v ^ 3 := by
  refine ⟨sub_nonneg.mpr (dist_le_sphericalArc u v), ?_⟩
  have ht : 0 ≤ sphericalArc u v / 2 := by linarith only [sphericalArc_nonneg u v]
  have hs := Real.abs_sub_sin_le (sphericalArc u v / 2)
  rw [abs_of_nonneg ht, abs_of_nonneg (sub_nonneg.mpr (Real.sin_le ht))] at hs
  have h₁ : sphericalArc u v - dist u v ≤ sphericalArc u v ^ 3 / 24 := by
    rw [dist_eq_two_mul_sin_sphericalArc]
    linarith only [hs]
  refine h₁.trans ?_
  have hpow := pow_le_pow_left₀ (sphericalArc_nonneg u v)
    (sphericalArc_le_pi_div_two_mul_dist u v) 3
  rw [mul_pow] at hpow
  rw [div_mul_eq_mul_div₀]
  exact div_le_div_of_nonneg_right hpow (by norm_num)

end NLW
