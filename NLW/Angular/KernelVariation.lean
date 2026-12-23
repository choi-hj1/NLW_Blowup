module

public import NLW.Angular.ChordAngle
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Variation of zonal kernels on a small cell -/

public section

open Set
open scoped InnerProductSpace

namespace NLW

/-- The cosine of the spherical arc is the inner product of its endpoints. -/
theorem cos_sphericalArc (y z : UnitSphere) :
    Real.cos (sphericalArc y z) = ⟪(y : Space), (z : Space)⟫_ℝ := by
  have h := abs_real_inner_le_norm (y : Space) (z : Space)
  rw [mem_sphere_zero_iff_norm.mp y.property, mem_sphere_zero_iff_norm.mp z.property, one_mul] at h
  exact Real.cos_arccos (abs_le.mp h).1 (abs_le.mp h).2

private theorem norm_perp_projection (y z : UnitSphere) :
    ‖(z : Space) - Real.cos (sphericalArc y z) • (y : Space)‖ = Real.sin (sphericalArc y z) := by
  let a := sphericalArc y z
  have hsin : 0 ≤ Real.sin a :=
    Real.sin_nonneg_of_nonneg_of_le_pi (sphericalArc_nonneg y z) (sphericalArc_le_pi y z)
  apply (sq_eq_sq₀ (norm_nonneg _) hsin).mp
  rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    mem_sphere_zero_iff_norm.mp y.property, mem_sphere_zero_iff_norm.mp z.property,
    real_inner_comm (y : Space) (z : Space), ← cos_sphericalArc, Real.sin_sq]
  ring

/-- The difference of the arcs to a fixed axis is bounded by the arc between the endpoints. -/
theorem abs_sphericalArc_sub_le_sphericalArc (y z z' : UnitSphere) :
    |sphericalArc y z - sphericalArc y z'| ≤ sphericalArc z z' := by
  let a := sphericalArc y z
  let b := sphericalArc y z'
  let v := (z : Space) - Real.cos a • (y : Space)
  let w := (z' : Space) - Real.cos b • (y : Space)
  have hinner : ⟪v, w⟫_ℝ =
      ⟪(z : Space), (z' : Space)⟫_ℝ - Real.cos a * Real.cos b := by
    dsimp only [v, w]
    rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_smul_left,
      real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp y.property,
      real_inner_comm (y : Space) (z : Space), ← cos_sphericalArc y z, ← cos_sphericalArc y z']
    ring
  have hcos : ⟪(z : Space), (z' : Space)⟫_ℝ ≤ Real.cos (|a - b|) := by
    have hc := real_inner_le_norm v w
    rw [hinner, show ‖v‖ = Real.sin a from norm_perp_projection y z,
      show ‖w‖ = Real.sin b from norm_perp_projection y z'] at hc
    rw [Real.cos_abs, Real.cos_sub]
    linarith only [hc]
  have hab : |a - b| ≤ Real.pi := by
    apply abs_le.mpr
    exact ⟨by linarith only [sphericalArc_nonneg y z, sphericalArc_le_pi y z'],
      by linarith only [sphericalArc_le_pi y z, sphericalArc_nonneg y z']⟩
  have h := Real.antitone_arccos hcos
  rw [Real.arccos_cos (abs_nonneg _) hab] at h
  exact h

private theorem chord_sq_eq_two_mul_one_sub_cos (u v : UnitSphere) :
    dist u v ^ 2 = 2 * (1 - Real.cos (sphericalArc u v)) := by
  change dist (u : Space) (v : Space) ^ 2 = _
  rw [dist_eq_norm, norm_sub_sq_real, cos_sphericalArc,
    mem_sphere_zero_iff_norm.mp u.property, mem_sphere_zero_iff_norm.mp v.property]
  ring

private theorem chord_le_angle_chord_add_dist (y z z' : UnitSphere) {θ : ℝ}
    (hθ : θ ∈ Icc (min (sphericalArc y z) (sphericalArc y z'))
      (max (sphericalArc y z) (sphericalArc y z'))) (hπ : θ ≤ Real.pi) :
    dist y z ≤ 2 * Real.sin (θ / 2) + dist z z' := by
  have hmono {u : UnitSphere} (hu : sphericalArc y u ≤ θ) : dist y u ≤ 2 * Real.sin (θ / 2) := by
    rw [dist_eq_two_mul_sin_sphericalArc]
    apply mul_le_mul_of_nonneg_left _ zero_le_two
    exact Real.sin_le_sin_of_le_of_le_pi_div_two
      (by linarith only [Real.pi_pos, sphericalArc_nonneg y u]) (by linarith only [hπ])
      (by linarith only [hu])
  rcases le_total (sphericalArc y z) (sphericalArc y z') with h | h
  · exact (hmono (by simpa only [min_eq_left h] using hθ.1)).trans
      (le_add_of_nonneg_right dist_nonneg)
  · have htri := dist_triangle y z' z
    rw [dist_comm z' z] at htri
    have hb : dist y z' ≤ 2 * Real.sin (θ / 2) :=
      hmono (by simpa only [min_eq_right h] using hθ.1)
    exact htri.trans (add_le_add hb le_rfl)

/-- Across a cell with chord diameter at most `1 / L`, the variation of a
zonal kernel retains the weighted derivative decay at the first endpoint. -/
theorem abs_zonal_profile_sub_le {L B : ℝ} (hL : 1 ≤ L)
    {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    (hbound : ∀ x : ℝ, |x| ≤ 1 →
      Real.sqrt (1 - x ^ 2) * |deriv f x| ≤ B / (1 + L ^ 2 * (1 - x)) ^ 2)
    (y z z' : UnitSphere) (hsmall : L * dist z z' ≤ 1) :
    |f ⟪(y : Space), (z : Space)⟫_ℝ - f ⟪(y : Space), (z' : Space)⟫_ℝ| ≤
      8 * B * dist z z' / (1 + L ^ 2 * (1 - ⟪(y : Space), (z : Space)⟫_ℝ)) ^ 2 := by
  let a := sphericalArc y z
  let b := sphericalArc y z'
  let g := fun θ => f (Real.cos θ)
  let M := 1 + L ^ 2 * (1 - Real.cos a)
  let S := Icc (min a b) (max a b)
  have hL₀ : 0 ≤ L := zero_le_one.trans hL
  have hM : 0 < M := by
    dsimp only [M]
    exact add_pos_of_pos_of_nonneg zero_lt_one
      (mul_nonneg (sq_nonneg L) (sub_nonneg.mpr (Real.cos_le_one _)))
  have hBdiv := (mul_nonneg (Real.sqrt_nonneg (1 - (0 : ℝ) ^ 2)) (abs_nonneg (deriv f 0))).trans
    (hbound 0 (by norm_num))
  have hB : 0 ≤ B := by
    have hd : 0 < (1 + L ^ 2 * (1 - (0 : ℝ))) ^ 2 := by
      simpa only [sub_zero, mul_one] using pow_pos (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg L)) 2
    simpa only [zero_mul] using (le_div_iff₀ hd).mp hBdiv
  have hg (θ : ℝ) : DifferentiableAt ℝ g θ :=
    (hf.differentiable (by simp) (Real.cos θ)).comp θ Real.differentiable_cos.differentiableAt
  have hD (θ : ℝ) (hθ : θ ∈ S) : ‖deriv g θ‖ ≤ 4 * B / M ^ 2 := by
    have hθ₀ : 0 ≤ θ :=
      (le_min (sphericalArc_nonneg y z) (sphericalArc_nonneg y z')).trans hθ.1
    have hθπ : θ ≤ Real.pi :=
      hθ.2.trans (max_le (sphericalArc_le_pi y z) (sphericalArc_le_pi y z'))
    let dθ := 2 * Real.sin (θ / 2)
    let N := 1 + L ^ 2 * (1 - Real.cos θ)
    have hN : 0 < N := add_pos_of_pos_of_nonneg zero_lt_one
      (mul_nonneg (sq_nonneg L) (sub_nonneg.mpr (Real.cos_le_one _)))
    have hdθsq : dθ ^ 2 = 2 * (1 - Real.cos θ) := by
      have h := Real.cos_two_mul_eq_one_sub (θ / 2)
      rw [show 2 * (θ / 2) = θ by ring] at h
      dsimp only [dθ]
      nlinarith only [h]
    have hM_eq : M = 1 + (L * dist y z) ^ 2 / 2 := by
      dsimp only [M, a]
      rw [mul_pow, chord_sq_eq_two_mul_one_sub_cos]
      ring
    have hN_eq : N = 1 + (L * dθ) ^ 2 / 2 := by
      dsimp only [N]
      rw [mul_pow, hdθsq]
      ring
    have hcmp : M ≤ 2 * N := by
      have htri := mul_le_mul_of_nonneg_left
        (chord_le_angle_chord_add_dist y z z' hθ hθπ) hL₀
      have hlin : L * dist y z ≤ L * dθ + 1 := by
        dsimp only [dθ]
        rw [mul_add] at htri
        exact htri.trans (add_le_add le_rfl hsmall)
      have hsq := pow_le_pow_left₀ (mul_nonneg hL₀ dist_nonneg) hlin 2
      rw [hM_eq, hN_eq]
      nlinarith only [hsq, sq_nonneg (L * dθ - 1)]
    have hCmpSq : M ^ 2 ≤ 4 * N ^ 2 := by
      have hs := pow_le_pow_left₀ hM.le hcmp 2
      nlinarith only [hs]
    have hsin := Real.sin_nonneg_of_nonneg_of_le_pi hθ₀ hθπ
    have hfst := ((hf.differentiable (by simp) (Real.cos θ)).hasDerivAt.comp θ
      (Real.hasDerivAt_cos θ)).deriv
    change ‖deriv (f ∘ Real.cos) θ‖ ≤ _
    rw [hfst, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg hsin, mul_comm]
    have hfd := hbound (Real.cos θ) (Real.abs_cos_le_one _)
    rw [← Real.sin_sq, Real.sqrt_sq hsin] at hfd
    refine hfd.trans ?_
    apply (div_le_div_iff₀ (pow_pos hN 2) (pow_pos hM 2)).mpr
    calc
      _ ≤ B * (4 * N ^ 2) := mul_le_mul_of_nonneg_left hCmpSq hB
      _ = _ := by ring
  have hMVT := (convex_Icc (min a b) (max a b)).norm_image_sub_le_of_norm_deriv_le
    (fun θ _ => hg θ) hD (show b ∈ S from ⟨min_le_right _ _, le_max_right _ _⟩)
    (show a ∈ S from ⟨min_le_left _ _, le_max_left _ _⟩)
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at hMVT
  have hang : |a - b| ≤ 2 * dist z z' := by
    calc
      _ ≤ sphericalArc z z' := abs_sphericalArc_sub_le_sphericalArc y z z'
      _ ≤ (Real.pi / 2) * dist z z' := sphericalArc_le_pi_div_two_mul_dist z z'
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [Real.pi_le_four]) dist_nonneg
  calc
    _ = |g a - g b| := by simp only [g, a, b, cos_sphericalArc]
    _ ≤ (4 * B / M ^ 2) * |a - b| := hMVT
    _ ≤ (4 * B / M ^ 2) * (2 * dist z z') :=
      mul_le_mul_of_nonneg_left hang (div_nonneg (mul_nonneg (by norm_num) hB) (sq_nonneg _))
    _ = _ := by
      simp only [M, a, cos_sphericalArc]
      ring

end NLW
