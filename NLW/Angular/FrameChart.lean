module

public import NLW.Angular.CoordinateChart
public import NLW.Cauchy.Sphere

import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Orthogonal projection charts centered at unit vectors

The last coordinate is indexed by `2 : Fin 3`. The planar coordinates are pairs,
with the disk defined using their two-dimensional Euclidean norm.
-/

public section

open scoped ContDiff InnerProductSpace

namespace NLW

/-- The last coordinate unit vector. -/
@[expose] def sphereNorthPole : Space := !₂[0, 0, 1]

/-- An orthogonal frame carrying the unit vector `p` to the last coordinate axis. -/
noncomputable def sphereFrame (p : UnitSphere) : Space ≃ₗᵢ[ℝ] Space :=
  (ℝ ∙ ((p : Space) - sphereNorthPole))ᗮ.reflection

/-- The chosen orthogonal frame sends its center to the north pole. -/
@[simp] theorem sphereFrame_apply_center (p : UnitSphere) :
    sphereFrame p (p : Space) = sphereNorthPole := by
  unfold sphereFrame
  apply Submodule.reflection_sub
  rw [mem_sphere_zero_iff_norm.mp p.property]
  have h : ‖sphereNorthPole‖ ^ 2 = (1 : ℝ) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    change (0 : ℝ) ^ 2 + 0 ^ 2 + 1 ^ 2 = 1 ^ 2
    norm_num
  exact ((sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp h).symm

/-- The squared Euclidean norm of the planar pair. -/
theorem frameChart_pair_norm_sq (y : ℝ × ℝ) :
    ‖(!₂[y.1, y.2] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = y.1 ^ 2 + y.2 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  rfl

/-- The open Euclidean disk of radius `J` in planar pair coordinates. -/
@[expose] def frameChartDisk (J : ℝ) : Set (ℝ × ℝ) :=
  {y | ‖(!₂[y.1, y.2] : EuclideanSpace ℝ (Fin 2))‖ < J}

/-- The lift from planar coordinates into the upper sphere in the frame at `p`. -/
@[expose] noncomputable def frameChart (p : UnitSphere) (J : ℝ) (y : ℝ × ℝ) : Space :=
  (sphereFrame p).symm !₂[y.1, y.2, projectionChartHeight J !₂[y.1, y.2]]

/-- The last coordinate of the lift is the positive-branch square-root height. -/
theorem frameChart_eq (p : UnitSphere) (J : ℝ) (y : ℝ × ℝ) :
    frameChart p J y = (sphereFrame p).symm !₂[y.1, y.2,
      Real.sqrt (J ^ 2 - (y.1 ^ 2 + y.2 ^ 2))] := by
  rw [frameChart, projectionChartHeight, frameChart_pair_norm_sq]

/-- Orthogonal projection onto the first two coordinates of the frame at `p`. -/
@[expose] noncomputable def frameProjection (p : UnitSphere) (x : Space) : ℝ × ℝ :=
  (sphereFrame p x 0, sphereFrame p x 1)

/-- The open hemisphere of the radius-`J` sphere facing `p`. -/
@[expose] def frameChartHemisphere (p : UnitSphere) (J : ℝ) : Set Space :=
  {x | ‖x‖ = J ∧ 0 < sphereFrame p x 2}

/-- The vertical frame coordinate is the ambient inner product with the center. -/
theorem sphereFrame_vertical_eq_inner (p : UnitSphere) (x : Space) :
    sphereFrame p x 2 = ⟪x, (p : Space)⟫_ℝ := by
  rw [← (sphereFrame p).inner_map_map x (p : Space), sphereFrame_apply_center,
    PiLp.inner_apply, Fin.sum_univ_three]
  change sphereFrame p x 2 =
    ⟪sphereFrame p x 0, (0 : ℝ)⟫_ℝ + ⟪sphereFrame p x 1, (0 : ℝ)⟫_ℝ +
      ⟪sphereFrame p x 2, (1 : ℝ)⟫_ℝ
  simp only [RCLike.inner_apply, RCLike.conj_to_real, zero_mul, zero_add, one_mul]

/-- The upper hemisphere consists of sphere points with positive inner product with the center. -/
theorem mem_frameChartHemisphere_iff {p : UnitSphere} {J : ℝ} {x : Space} :
    x ∈ frameChartHemisphere p J ↔ ‖x‖ = J ∧ 0 < ⟪x, (p : Space)⟫_ℝ := by
  change (‖x‖ = J ∧ 0 < sphereFrame p x 2) ↔ _
  rw [sphereFrame_vertical_eq_inner]

/-- Projection recovers the original planar pair. -/
@[simp] theorem frameProjection_frameChart (p : UnitSphere) (J : ℝ) (y : ℝ × ℝ) :
    frameProjection p (frameChart p J y) = y := by
  rw [frameProjection, frameChart, LinearIsometryEquiv.apply_symm_apply]
  rfl

/-- The lift of the origin is the physical center of the chart. -/
@[simp] theorem frameChart_zero (p : UnitSphere) {J : ℝ} (hJ : 0 ≤ J) :
    frameChart p J 0 = J • (p : Space) := by
  apply (sphereFrame p).injective
  rw [frameChart_eq, LinearIsometryEquiv.apply_symm_apply, map_smul,
    sphereFrame_apply_center]
  have hs : Real.sqrt (J ^ 2 - ((0 : ℝ) ^ 2 + 0 ^ 2)) = J := by
    simpa only [zero_pow two_ne_zero, add_zero, sub_zero] using Real.sqrt_sq hJ
  change !₂[(0 : ℝ), 0, Real.sqrt (J ^ 2 - (0 ^ 2 + 0 ^ 2))] = J • sphereNorthPole
  rw [hs]
  apply PiLp.ext
  intro i
  fin_cases i
  · change (0 : ℝ) = J * 0
    rw [mul_zero]
  · change (0 : ℝ) = J * 0
    rw [mul_zero]
  · change J = J * 1
    rw [mul_one]

/-- The lift has ambient norm `J` throughout the closed Euclidean disk. -/
theorem norm_frameChart (p : UnitSphere) {J : ℝ} {y : ℝ × ℝ}
    (hy : ‖(!₂[y.1, y.2] : EuclideanSpace ℝ (Fin 2))‖ ≤ J) :
    ‖frameChart p J y‖ = J := by
  apply (sq_eq_sq₀ (norm_nonneg _) ((norm_nonneg _).trans hy)).mp
  rw [frameChart, LinearIsometryEquiv.norm_map, EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_three]
  change y.1 ^ 2 + y.2 ^ 2 + projectionChartHeight J !₂[y.1, y.2] ^ 2 = J ^ 2
  rw [← frameChart_pair_norm_sq y]
  exact projection_chart_sphere_identity hy

/-- The lift maps the open disk to the upper hemisphere. -/
theorem frameChart_mem_hemisphere (p : UnitSphere) {J : ℝ} {y : ℝ × ℝ}
    (hy : y ∈ frameChartDisk J) : frameChart p J y ∈ frameChartHemisphere p J := by
  change ‖(!₂[y.1, y.2] : EuclideanSpace ℝ (Fin 2))‖ < J at hy
  refine ⟨norm_frameChart p hy.le, ?_⟩
  rw [frameChart, LinearIsometryEquiv.apply_symm_apply]
  exact projection_chart_height_pos hy

private theorem frameProjection_norm_sq_add (p : UnitSphere) (x : Space) :
    ‖(!₂[(frameProjection p x).1, (frameProjection p x).2] :
      EuclideanSpace ℝ (Fin 2))‖ ^ 2 + (sphereFrame p x 2) ^ 2 = ‖x‖ ^ 2 := by
  calc
    _ = ‖sphereFrame p x‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq (sphereFrame p x), Fin.sum_univ_three,
        frameChart_pair_norm_sq]
      rfl
    _ = _ := by rw [LinearIsometryEquiv.norm_map]

/-- Projection sends the upper hemisphere into the open Euclidean disk. -/
theorem frameProjection_mem_disk {p : UnitSphere} {J : ℝ} {x : Space}
    (hx : x ∈ frameChartHemisphere p J) : frameProjection p x ∈ frameChartDisk J := by
  obtain ⟨hn, hz⟩ := hx
  have hsq := frameProjection_norm_sq_add p x
  rw [hn] at hsq
  change ‖(!₂[(frameProjection p x).1, (frameProjection p x).2] :
    EuclideanSpace ℝ (Fin 2))‖ < J
  apply lt_of_not_ge
  intro hle
  have hpow := pow_le_pow_left₀ (hn ▸ norm_nonneg x) hle 2
  linarith only [hsq, hpow, sq_pos_of_pos hz]

/-- Lifting the projection of an upper-hemisphere point recovers that point. -/
theorem frameChart_frameProjection {p : UnitSphere} {J : ℝ} {x : Space}
    (hx : x ∈ frameChartHemisphere p J) : frameChart p J (frameProjection p x) = x := by
  obtain ⟨hn, hz⟩ := hx
  have hsq := frameProjection_norm_sq_add p x
  rw [hn] at hsq
  have hs : projectionChartHeight J !₂[(frameProjection p x).1, (frameProjection p x).2] =
      sphereFrame p x 2 := by
    rw [projectionChartHeight, show J ^ 2 - ‖(!₂[(frameProjection p x).1,
      (frameProjection p x).2] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = (sphereFrame p x 2) ^ 2
      from sub_eq_of_eq_add (hsq.symm.trans (add_comm _ _)), Real.sqrt_sq hz.le]
  apply (sphereFrame p).injective
  rw [frameChart, LinearIsometryEquiv.apply_symm_apply, hs]
  apply PiLp.ext
  intro i
  fin_cases i <;> rfl

/-- The lift restricts to a bijection between the open disk and the upper hemisphere. -/
theorem frameChart_bijOn (p : UnitSphere) (J : ℝ) :
    Set.BijOn (frameChart p J) (frameChartDisk J) (frameChartHemisphere p J) := by
  refine ⟨fun _ hy => frameChart_mem_hemisphere p hy, ?_, ?_⟩
  · intro y _ z _ h
    simpa only [frameProjection_frameChart] using congrArg (frameProjection p) h
  · intro x hx
    exact ⟨frameProjection p x, frameProjection_mem_disk hx, frameChart_frameProjection hx⟩

/-- Projection is 1-Lipschitz from ambient Euclidean space to the default pair norm. -/
theorem lipschitzWith_frameProjection (p : UnitSphere) :
    LipschitzWith 1 (frameProjection p) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x z
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
  change max ‖sphereFrame p x 0 - sphereFrame p z 0‖
    ‖sphereFrame p x 1 - sphereFrame p z 1‖ ≤ ‖x - z‖
  rw [← (sphereFrame p).norm_map (x - z)]
  simpa only [map_sub, PiLp.sub_apply] using
    (max_le (PiLp.norm_apply_le (sphereFrame p (x - z)) 0)
      (PiLp.norm_apply_le (sphereFrame p (x - z)) 1))

/-- The chart lift is differentiable to every order at points of the open disk. -/
theorem contDiffAt_frameChart {n : WithTop ℕ∞} (p : UnitSphere) {J : ℝ} {y : ℝ × ℝ}
    (hy : y ∈ frameChartDisk J) : ContDiffAt ℝ n (frameChart p J) y := by
  let toPlane := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm
  let toSpace := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm
  have hplane : ContDiffAt ℝ n (fun z : ℝ × ℝ => !₂[z.1, z.2]) y := by
    refine toPlane.contDiff.contDiffAt.comp y (contDiffAt_pi.mpr ?_)
    intro i
    fin_cases i
    · exact contDiff_fst.contDiffAt
    · exact contDiff_snd.contDiffAt
  have hheight : ContDiffAt ℝ n
      (fun z : ℝ × ℝ => projectionChartHeight J !₂[z.1, z.2]) y :=
    ContDiffAt.comp (g := projectionChartHeight J) y
      (contDiffAt_projection_chart_height hy) hplane
  refine (sphereFrame p).symm.toContinuousLinearEquiv.contDiff.contDiffAt.comp y
    (toSpace.contDiff.contDiffAt.comp y (contDiffAt_pi.mpr ?_))
  intro i
  fin_cases i
  · exact contDiff_fst.contDiffAt
  · exact contDiff_snd.contDiffAt
  · exact hheight

/-- The lift is smooth on the open projection disk. -/
theorem contDiffOn_frameChart {n : WithTop ℕ∞} (p : UnitSphere) (J : ℝ) :
    ContDiffOn ℝ n (frameChart p J) (frameChartDisk J) :=
  fun _ hy => (contDiffAt_frameChart p hy).contDiffWithinAt

/-- Projection is smooth on the whole ambient space. -/
theorem contDiff_frameProjection {n : WithTop ℕ∞} (p : UnitSphere) :
    ContDiff ℝ n (frameProjection p) :=
  let h := (sphereFrame p).toContinuousLinearEquiv.contDiff (n := n)
  ((PiLp.proj 2 (fun _ : Fin 3 => ℝ) (𝕜 := ℝ) 0).contDiff.comp h).prodMk
    ((PiLp.proj 2 (fun _ : Fin 3 => ℝ) (𝕜 := ℝ) 1).contDiff.comp h)

end NLW
