module

public import NLW.Radial.WavePacketActualShell

import all NLW.Angular.FrameChart
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The regions of separated charts are disjoint

Section 3.3, the packets on the sphere, and Lemma 5.5, the passage to the sphere in its proof. The
centers of the charts are separated by `20 d₁` on the sphere of radius `J`, that is by `20 d` on the
sphere of radius `R = J / ε` with `d = d₁ / ε`. Hence the regions of radius `6 d` about the centers
are disjoint.
-/

public section

open Set
open scoped InnerProductSpace

namespace NLW

variable {p p' w : UnitSphere} {R r d : ℝ}

/-- The distance of a point of a region from the center of the region. -/
theorem mul_dist_le_of_mem_wavePacketRegion (hR : 0 < R) (h : w ∈ wavePacketRegion p R r) :
    2 * (R * dist w p) ≤ 3 * r := by
  obtain ⟨h₀, h₁⟩ := h
  let t : ℝ := sphereFrame p (w : Space) 2
  have hw : ‖(w : Space)‖ = 1 := mem_sphere_zero_iff_norm.1 w.2
  have hp : ‖(p : Space)‖ = 1 := mem_sphere_zero_iff_norm.1 p.2
  have ht : t = ⟪(w : Space), (p : Space)⟫_ℝ := sphereFrame_vertical_eq_inner p w
  have ht₁ : t ≤ 1 := by
    rw [ht]
    refine (real_inner_le_norm _ _).trans_eq ?_
    rw [hw, hp, one_mul]
  have hd : dist w p ^ 2 = 2 - 2 * t := by
    rw [Subtype.dist_eq, dist_eq_norm, norm_sub_sq_real, hw, hp, ← ht]
    ring
  have hs := frameProjection_norm_sq_add p (R • (w : Space))
  have h₂ : sphereFrame p (R • (w : Space)) 2 = R * t := by
    rw [map_smul]
    rfl
  rw [h₂, norm_smul, hw, mul_one, Real.norm_of_nonneg hR.le] at hs
  set n := ‖(!₂[(frameProjection p (R • (w : Space))).1, (frameProjection p (R • (w : Space))).2] :
    EuclideanSpace ℝ (Fin 2))‖
  have hn : 0 ≤ n := norm_nonneg _
  have h₃ : 0 ≤ R ^ 2 * ((1 - t) * t) :=
    mul_nonneg (sq_nonneg R) (mul_nonneg (sub_nonneg.2 ht₁) h₀.le)
  have h₄ : (R * dist w p) ^ 2 ≤ 2 * n ^ 2 := by
    rw [mul_pow, hd]
    linarith only [hs, h₃, show R ^ 2 * (2 - 2 * t) = 2 * (R ^ 2 - (R * t) ^ 2) -
      2 * (R ^ 2 * ((1 - t) * t)) by ring]
  have h₅ : 2 * (R * dist w p) ≤ 3 * n := by
    refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
    linarith only [h₄, sq_nonneg n, show (2 * (R * dist w p)) ^ 2 = 4 * (R * dist w p) ^ 2 by ring,
      show (3 * n) ^ 2 = 9 * n ^ 2 by ring]
  exact h₅.trans (mul_le_mul_of_nonneg_left h₁.le (by norm_num))

/-- Charts whose centers are separated by `20 d` have disjoint regions of radius `6 d`. -/
theorem disjoint_wavePacketRegion (hR : 0 < R) (hd : 0 < d) (h : 20 * (d / R) ≤ dist p p') :
    Disjoint (wavePacketRegion p R (6 * d)) (wavePacketRegion p' R (6 * d)) := by
  rw [Set.disjoint_left]
  intro w h₁ h₂
  have h₃ := mul_dist_le_of_mem_wavePacketRegion hR h₁
  have h₄ := mul_dist_le_of_mem_wavePacketRegion hR h₂
  have h₅ : R * dist p p' ≤ R * dist w p + R * dist w p' := by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (dist_triangle_left p p' w) hR.le
  have h₆ : 20 * d ≤ R * dist p p' := by
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h hR.le)
    rw [mul_left_comm, mul_div_cancel₀ _ hR.ne']
  linarith only [h₃, h₄, h₅, h₆, hd]

end NLW
