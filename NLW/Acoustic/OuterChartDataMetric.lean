module

public import NLW.Acoustic.OuterChartDataFrameFlow
public import NLW.Acoustic.SeedTaperResidual
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # The spherical and the flat angular operator in a chart

Section 3.3, (3.17) and (3.24). In a projection chart of the sphere of radius `J`, with the angles
translated, the half sum of the squares of the scaled rotations is the flat operator `𝒴₁² + 𝒴₂²`, `𝒴
= 𝒦 + ε ∂_y` (`ε ∇_ω` in the paper), minus `J⁻²` times an explicit operator with coefficients of
degree at most two in the chart position.
-/

public section

noncomputable section

open Set Filter
open scoped Topology ContDiff

namespace NLW

local notation "Lift" => (ℝ × (ℝ × ℝ)) × (ℝ × ℝ)
local notation "Plane" => Fin 3 × Fin 3

/-- The direction `𝒦_v + ε ∂_{y_v}` in the layer coordinates, for `ε = e` and angular
speed `s`. -/
@[expose] def outerChartFlatDir (e s : ℝ) (v : Fin 2) : Lift :=
  ((0, (if v = 0 then e else 0, if v = 0 then 0 else e)), if v = 0 then (s, 0) else (0, s))

namespace SeedTaperAtlas

variable {ι K : Type*} (A : SeedTaperAtlas ι K)

/-- The derivative in the flat direction `𝒴_v` in a chart. -/
@[expose] def outerChartFlat (v : Fin 2) (F : K → Lift → ℝ) (k : K) (q : Lift) : ℝ :=
  fderiv ℝ (F k) q (outerChartFlatDir (A.eps (A.base k)) A.shear v)

/-- The operator which multiplies `-J⁻²` in the difference between the spherical and the
flat angular operator. -/
@[expose] def outerChartMetricRest (F : K → Lift → ℝ) (k : K) (q : Lift) : ℝ :=
  q.1.2.1 ^ 2 * A.outerChartFlat 0 (A.outerChartFlat 0 F) k q +
    q.1.2.1 * q.1.2.2 * (A.outerChartFlat 0 (A.outerChartFlat 1 F) k q +
      A.outerChartFlat 1 (A.outerChartFlat 0 F) k q) +
    q.1.2.2 ^ 2 * A.outerChartFlat 1 (A.outerChartFlat 1 F) k q +
    2 * A.eps (A.base k) * (q.1.2.1 * A.outerChartFlat 0 F k q +
      q.1.2.2 * A.outerChartFlat 1 F k q)

/-- The combinations of the two flat directions. -/
private def flatMap (k : K) : ℝ × ℝ →L[ℝ] Lift :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (outerChartFlatDir (A.eps (A.base k)) A.shear 0) +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (outerChartFlatDir (A.eps (A.base k)) A.shear 1)

private theorem flatMap_apply (k : K) (u : ℝ × ℝ) : A.flatMap k u =
    u.1 • outerChartFlatDir (A.eps (A.base k)) A.shear 0 +
      u.2 • outerChartFlatDir (A.eps (A.base k)) A.shear 1 := rfl

private theorem flatMap_eq (k : K) (u : ℝ × ℝ) :
    A.flatMap k u = ((0, A.eps (A.base k) • u), A.shear • u) := by
  rw [flatMap_apply]
  ext <;> simp [outerChartFlatDir, mul_comm]

private theorem rotDir_eq (a : Plane) (k : K) (q : Lift) :
    A.rotDir a k q = A.flatMap k (A.outerChartFrameAt a k q.1.2) :=
  (A.flatMap_eq k _).symm

/-- The derivative of a rotation field along itself in the layer coordinates. -/
private theorem fderiv_rotDir (a : Plane) {k : K} {p : Lift} (hp : p.1.2 ∈ A.disk k) :
    fderiv ℝ (A.rotDir a k) p (A.rotDir a k p) = A.eps (A.base k) • A.flatMap k
      (fderiv ℝ (A.outerChartFrameAt a k) p.1.2 (A.outerChartFrameAt a k p.1.2)) := by
  let Y := (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp
    (ContinuousLinearMap.fst ℝ (ℝ × (ℝ × ℝ)) (ℝ × ℝ))
  have h₁ : HasFDerivAt (fun q : Lift ↦ A.flatMap k (A.outerChartFrameAt a k q.1.2))
      ((A.flatMap k).comp ((fderiv ℝ (A.outerChartFrameAt a k) p.1.2).comp Y)) p :=
    (A.flatMap k).hasFDerivAt.comp p
      (HasFDerivAt.comp p (A.outerChartFrameAt_hasFDerivAt a hp) Y.hasFDerivAt)
  have h₂ : A.rotDir a k = fun q ↦ A.flatMap k (A.outerChartFrameAt a k q.1.2) :=
    funext fun q ↦ A.rotDir_eq a k q
  rw [h₂, h₁.fderiv]
  change A.flatMap k (fderiv ℝ (A.outerChartFrameAt a k) p.1.2
    (Y (A.flatMap k (A.outerChartFrameAt a k p.1.2)))) = _
  have h₃ : Y (A.flatMap k (A.outerChartFrameAt a k p.1.2)) =
      A.eps (A.base k) • A.outerChartFrameAt a k p.1.2 := by
    rw [flatMap_eq]
    rfl
  rw [h₃, map_smul, map_smul]

private theorem bilinear_combo (B : Lift →L[ℝ] Lift →L[ℝ] ℝ) (a b : ℝ) (x y : Lift) :
    B (a • x + b • y) (a • x + b • y) =
      a * a * B x x + a * b * (B x y + B y x) + b * b * B y y := by
  have h₁ : B (a • x + b • y) = a • B x + b • B y := by rw [map_add, map_smul, map_smul]
  have h₂ (u : Lift) : (a • B x + b • B y) u = a * B x u + b * B y u := rfl
  rw [h₁, h₂, map_add, map_add, map_smul, map_smul, map_smul, map_smul]
  simp only [smul_eq_mul]
  ring

section Second

variable {A} {F : K → Lift → ℝ} {k : K} {p : Lift} (hF : ContDiffAt ℝ ∞ (F k) p)
include hF

private theorem second_differentiable : DifferentiableAt ℝ (fderiv ℝ (F k)) p :=
  (hF.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)

private theorem flat_flat (u v : Fin 2) : A.outerChartFlat u (A.outerChartFlat v F) k p =
    fderiv ℝ (fderiv ℝ (F k)) p (outerChartFlatDir (A.eps (A.base k)) A.shear u)
      (outerChartFlatDir (A.eps (A.base k)) A.shear v) := by
  have h := ((ContinuousLinearMap.apply ℝ ℝ
    (outerChartFlatDir (A.eps (A.base k)) A.shear v)).hasFDerivAt.comp p
      (second_differentiable hF).hasFDerivAt).fderiv
  exact DFunLike.congr_fun h _

private theorem rot_rot (a : Plane) (hp : p.1.2 ∈ A.disk k) : A.rot a (A.rot a F) k p =
    A.eps (A.base k) * fderiv ℝ (F k) p (A.flatMap k (fderiv ℝ (A.outerChartFrameAt a k) p.1.2
      (A.outerChartFrameAt a k p.1.2))) +
    ((A.outerChartFrameAt a k p.1.2).1 * (A.outerChartFrameAt a k p.1.2).1 *
        A.outerChartFlat 0 (A.outerChartFlat 0 F) k p +
      (A.outerChartFrameAt a k p.1.2).1 * (A.outerChartFrameAt a k p.1.2).2 *
        (A.outerChartFlat 0 (A.outerChartFlat 1 F) k p +
          A.outerChartFlat 1 (A.outerChartFlat 0 F) k p) +
      (A.outerChartFrameAt a k p.1.2).2 * (A.outerChartFrameAt a k p.1.2).2 *
        A.outerChartFlat 1 (A.outerChartFlat 1 F) k p) := by
  have hr := (contDiffAt_rotDir (A := A) a k hp).differentiableAt (by simp)
  have h₁ := ((second_differentiable hF).hasFDerivAt.clm_apply hr.hasFDerivAt).fderiv
  have h₂ : A.rot a (A.rot a F) k p =
      fderiv ℝ (F k) p (fderiv ℝ (A.rotDir a k) p (A.rotDir a k p)) +
        fderiv ℝ (fderiv ℝ (F k)) p (A.rotDir a k p) (A.rotDir a k p) :=
    DFunLike.congr_fun h₁ _
  rw [h₂, A.fderiv_rotDir a hp, map_smul, smul_eq_mul, A.rotDir_eq, flat_flat hF, flat_flat hF,
    flat_flat hF, flat_flat hF]
  rw [add_right_inj, A.flatMap_apply k (A.outerChartFrameAt a k p.1.2)]
  rw [bilinear_combo]

/-- Section 3.3, the spherical Laplacian in a projection chart with translated angles, at a point
over the chart disk where the function is smooth: the half sum of the squares of the scaled
rotations is `𝒴₁² + 𝒴₂²` minus `J⁻²` times `outerChartMetricRest`. The formula is exact. -/
theorem half_sum_rot_rot_eq_flat (hp : p.1.2 ∈ A.disk k) :
    1 / 2 * ∑ a, A.rot a (A.rot a F) k p =
      A.outerChartFlat 0 (A.outerChartFlat 0 F) k p +
        A.outerChartFlat 1 (A.outerChartFlat 1 F) k p -
          (A.radius (A.base k) ^ 2)⁻¹ * A.outerChartMetricRest F k p := by
  obtain ⟨g₀₀, g₀₁, g₁₁⟩ := A.half_sum_frame_mul (q := p) hp
  have hflow := A.half_sum_fderiv_outerChartFrameAt hp
  have h₁ : 1 / 2 * ∑ a, fderiv ℝ (F k) p (A.flatMap k (fderiv ℝ (A.outerChartFrameAt a k) p.1.2
      (A.outerChartFrameAt a k p.1.2))) = -(2 / A.radius (A.base k) ^ 2) *
        (p.1.2.1 * A.outerChartFlat 0 F k p + p.1.2.2 * A.outerChartFlat 1 F k p) := by
    have h₂ := congrArg (fun u ↦ fderiv ℝ (F k) p (A.flatMap k u)) hflow
    simp only [map_smul, map_sum, smul_eq_mul] at h₂
    rw [h₂, A.flatMap_apply, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    rfl
  simp only [rot_rot hF _ hp, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  change 1 / 2 * ∑ a, (A.outerChartFrameAt a k p.1.2).1 * (A.outerChartFrameAt a k p.1.2).1 = _
    at g₀₀
  change 1 / 2 * ∑ a, (A.outerChartFrameAt a k p.1.2).1 * (A.outerChartFrameAt a k p.1.2).2 = _
    at g₀₁
  change 1 / 2 * ∑ a, (A.outerChartFrameAt a k p.1.2).2 * (A.outerChartFrameAt a k p.1.2).2 = _
    at g₁₁
  unfold outerChartMetricRest
  linear_combination A.eps (A.base k) * h₁ +
    A.outerChartFlat 0 (A.outerChartFlat 0 F) k p * g₀₀ +
    (A.outerChartFlat 0 (A.outerChartFlat 1 F) k p +
      A.outerChartFlat 1 (A.outerChartFlat 0 F) k p) * g₀₁ +
    A.outerChartFlat 1 (A.outerChartFlat 1 F) k p * g₁₁

end Second

/-- The same formula for the squares of first derivatives. -/
theorem half_sum_rot_sq_eq_flat (F : K → Lift → ℝ) {k : K} {p : Lift} (hp : p.1.2 ∈ A.disk k) :
    1 / 2 * ∑ a, A.rot a F k p ^ 2 =
      A.outerChartFlat 0 F k p ^ 2 + A.outerChartFlat 1 F k p ^ 2 -
        (A.radius (A.base k) ^ 2)⁻¹ *
          (p.1.2.1 * A.outerChartFlat 0 F k p + p.1.2.2 * A.outerChartFlat 1 F k p) ^ 2 := by
  obtain ⟨g₀₀, g₀₁, g₁₁⟩ := A.half_sum_frame_mul (q := p) hp
  have h₁ (a : Plane) : A.rot a F k p = (A.frame a k p).1 * A.outerChartFlat 0 F k p +
      (A.frame a k p).2 * A.outerChartFlat 1 F k p := by
    change fderiv ℝ (F k) p (A.rotDir a k p) = _
    rw [A.rotDir_eq, A.flatMap_apply, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    rfl
  have h₂ (a : Plane) : A.rot a F k p ^ 2 =
      (A.frame a k p).1 * (A.frame a k p).1 * A.outerChartFlat 0 F k p ^ 2 +
        (A.frame a k p).1 * (A.frame a k p).2 *
          (2 * (A.outerChartFlat 0 F k p * A.outerChartFlat 1 F k p)) +
        (A.frame a k p).2 * (A.frame a k p).2 * A.outerChartFlat 1 F k p ^ 2 := by
    rw [h₁]
    ring
  simp only [h₂, Finset.sum_add_distrib, ← Finset.sum_mul]
  linear_combination A.outerChartFlat 0 F k p ^ 2 * g₀₀ +
    2 * (A.outerChartFlat 0 F k p * A.outerChartFlat 1 F k p) * g₀₁ +
    A.outerChartFlat 1 F k p ^ 2 * g₁₁

end SeedTaperAtlas

end NLW
