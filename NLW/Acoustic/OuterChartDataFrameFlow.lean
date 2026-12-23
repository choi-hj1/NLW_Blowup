module

public import NLW.Acoustic.SeedTaperGram
import NLW.Angular.ChartSourceJets
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # The derivatives of the rotation fields along themselves in a chart

Section 3.3, (3.24). In the projection chart of the sphere of radius `J` the half sum of the
derivatives of the rotation fields along themselves is `-2 y / J²`. The formula for the spherical
Laplacian in the chart is in `OuterChartDataMetric`.
-/

public section

noncomputable section

open Set Filter
open scoped Topology ContDiff

namespace NLW

local notation "Lift" => (ℝ × (ℝ × ℝ)) × (ℝ × ℝ)
local notation "Plane" => Fin 3 × Fin 3

/-- The identity `½ Σ (v_i b_j - v_j b_i)(w_i c_j - w_j c_i) = (v·w)(b·c) - (v·c)(b·w)`. -/
private theorem half_sum_cross_mul (v w b c : Fin 3 → ℝ) :
    1 / 2 * ∑ a : Plane, (v a.1 * b a.2 - v a.2 * b a.1) * (w a.1 * c a.2 - w a.2 * c a.1) =
      (∑ i, v i * w i) * (∑ i, b i * c i) - (∑ i, v i * c i) * ∑ i, b i * w i := by
  simp only [Fintype.sum_prod_type, Fin.sum_univ_three]
  ring

/-- The generator of a rotation in a coordinate plane. -/
private def cross (a : Plane) : Space →L[ℝ] Space :=
  (PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) (𝕜 := ℝ) a.1).smulRight (EuclideanSpace.basisFun (Fin 3) ℝ a.2) -
    (PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) (𝕜 := ℝ) a.2).smulRight
      (EuclideanSpace.basisFun (Fin 3) ℝ a.1)

private theorem cross_apply (a : Plane) (v : Space) : cross a v =
    v a.1 • EuclideanSpace.basisFun (Fin 3) ℝ a.2 -
      v a.2 • EuclideanSpace.basisFun (Fin 3) ℝ a.1 := rfl

/-- The coordinate vectors of the frame at a point of the sphere. -/
private def axis (c : UnitSphere) (m : Fin 3) : Space :=
  (sphereFrame c).symm (EuclideanSpace.basisFun (Fin 3) ℝ m)

private theorem frame_apply (c : UnitSphere) (m : Fin 3) (x : Space) :
    sphereFrame c x m = ∑ l, x l * axis c m l := by
  have h₁ : inner ℝ (axis c m) x = sphereFrame c x m := by
    rw [axis, ← (sphereFrame c).inner_map_map, LinearIsometryEquiv.apply_symm_apply,
      EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left, map_one, one_mul]
  rw [← h₁, PiLp.inner_apply]
  rfl

private theorem axis_inner (c : UnitSphere) (m n : Fin 3) :
    ∑ l, axis c m l * axis c n l = if m = n then 1 else 0 := by
  rw [← frame_apply c n, axis, LinearIsometryEquiv.apply_symm_apply,
    EuclideanSpace.basisFun_apply, PiLp.single_apply]
  simp only [eq_comm]

private theorem frame_cross (c : UnitSphere) (m : Fin 3) (a : Plane) (v : Space) :
    sphereFrame c (cross a v) m = v a.1 * axis c m a.2 - v a.2 * axis c m a.1 := by
  have h₁ (l : Fin 3) : sphereFrame c (EuclideanSpace.basisFun (Fin 3) ℝ l) m = axis c m l := by
    rw [frame_apply, Finset.sum_eq_single l]
    · simp
    · intro j _ hj
      simp [hj]
    · exact fun hl ↦ (hl (Finset.mem_univ l)).elim
  rw [cross_apply, map_sub, map_smul, map_smul, PiLp.sub_apply, PiLp.smul_apply,
    PiLp.smul_apply, h₁, h₁]
  rfl

/-- The pairing of two generators in the frame. -/
private theorem half_sum_frame_cross (c : UnitSphere) (i n : Fin 3) (v w : Space) :
    1 / 2 * ∑ a, sphereFrame c (cross a v) i * sphereFrame c (cross a w) n =
      (∑ l, v l * w l) * (if i = n then 1 else 0) - sphereFrame c v n * sphereFrame c w i := by
  simp only [frame_cross]
  rw [half_sum_cross_mul, axis_inner, frame_apply c n v, frame_apply c i w]
  simp only [mul_comm]

namespace SeedTaperAtlas

variable {ι K : Type*} (A : SeedTaperAtlas ι K)

/-- The velocity of a rotation field in the chart as a function of the chart position. -/
@[expose] def outerChartFrameAt (a : Plane) (k : K) (y : ℝ × ℝ) : ℝ × ℝ := A.frame a k ((0, y), 0)

theorem outerChartFrameAt_eq (a : Plane) (k : K) (q : Lift) :
    A.frame a k q = A.outerChartFrameAt a k q.1.2 := rfl

private theorem frameAt_eq (a : Plane) (k : K) (y : ℝ × ℝ) : A.outerChartFrameAt a k y =
    frameProjectionCLM (A.center k) (cross a (A.point k y : Space)) := by
  rw [frameProjectionCLM_apply, cross_apply]
  rfl

private theorem point_differentiableAt {k : K} {y : ℝ × ℝ} (hy : y ∈ A.disk k) :
    DifferentiableAt ℝ (fun y ↦ (A.point k y : Space)) y := by
  have h₁ : ContDiffAt ℝ 1 (fun y ↦ (A.radius (A.base k))⁻¹ •
      frameChart (A.center k) (A.radius (A.base k)) y) y :=
    (contDiffAt_frameChart (A.center k) (A.mem_chartDisk hy)).const_smul _
  refine (h₁.differentiableAt one_ne_zero).congr_of_eventuallyEq ?_
  filter_upwards [(A.disk_open k).mem_nhds hy] with z hz
  exact A.coe_point hz

/-- The derivative of the inverse chart is orthogonal to the point. -/
private theorem point_orthogonal {k : K} {y : ℝ × ℝ} (hy : y ∈ A.disk k) (h : ℝ × ℝ) :
    ∑ l, (A.point k y : Space) l * fderiv ℝ (fun y ↦ (A.point k y : Space)) y h l = 0 := by
  have h₁ := (A.point_differentiableAt hy).hasFDerivAt
  have h₂ := (h₁.norm_sq).fderiv
  have h₃ : (fun y ↦ ‖(A.point k y : Space)‖ ^ 2) = fun _ ↦ (1 : ℝ) := by
    funext z
    rw [mem_sphere_zero_iff_norm.mp (A.point k z).property, one_pow]
  rw [h₃, fderiv_fun_const] at h₂
  have h₄ := DFunLike.congr_fun h₂ h
  have h₅ : (0 : ℝ) = 2 * inner ℝ (A.point k y : Space)
      (fderiv ℝ (fun y ↦ (A.point k y : Space)) y h) := by
    simpa using h₄
  rw [PiLp.inner_apply] at h₅
  have h₆ : ∑ l, inner ℝ ((A.point k y : Space) l)
      (fderiv ℝ (fun y ↦ (A.point k y : Space)) y h l) = 0 := by linarith
  refine Eq.trans (Finset.sum_congr rfl fun l _ ↦ ?_) h₆
  exact mul_comm _ _

private theorem projection_point {k : K} {y : ℝ × ℝ} (hy : y ∈ A.disk k) :
    frameProjectionCLM (A.center k) (A.point k y : Space) = (A.radius (A.base k))⁻¹ • y := by
  rw [A.coe_point hy, map_smul, frameProjectionCLM_apply, frameProjection_frameChart]

/-- The chart is a left inverse of the inverse chart. -/
private theorem projection_deriv {k : K} {y : ℝ × ℝ} (hy : y ∈ A.disk k) (h : ℝ × ℝ) :
    frameProjectionCLM (A.center k) (fderiv ℝ (fun y ↦ (A.point k y : Space)) y h) =
      (A.radius (A.base k))⁻¹ • h := by
  have h₁ := (frameProjectionCLM (A.center k)).hasFDerivAt.comp y
    (A.point_differentiableAt hy).hasFDerivAt
  have h₂ : (fun y ↦ (A.radius (A.base k))⁻¹ • y) =ᶠ[𝓝 y]
      frameProjectionCLM (A.center k) ∘ fun y ↦ (A.point k y : Space) := by
    filter_upwards [(A.disk_open k).mem_nhds hy] with z hz
    exact (A.projection_point hz).symm
  have h₃ := (h₁.congr_of_eventuallyEq h₂).unique
    ((hasFDerivAt_id y).const_smul (A.radius (A.base k))⁻¹)
  exact DFunLike.congr_fun h₃ h

theorem outerChartFrameAt_hasFDerivAt (a : Plane) {k : K} {y : ℝ × ℝ} (hy : y ∈ A.disk k) :
    HasFDerivAt (A.outerChartFrameAt a k) (fderiv ℝ (A.outerChartFrameAt a k) y) y := by
  have h₁ : A.outerChartFrameAt a k = fun y ↦
      ((frameProjectionCLM (A.center k)).comp (cross a)) (A.point k y : Space) :=
    funext fun y ↦ A.frameAt_eq a k y
  rw [h₁]
  exact (((frameProjectionCLM (A.center k)).comp (cross a)).differentiableAt.comp y
    (A.point_differentiableAt hy)).hasFDerivAt

private theorem fderiv_frameAt (a : Plane) {k : K} {y : ℝ × ℝ} (hy : y ∈ A.disk k) (h : ℝ × ℝ) :
    fderiv ℝ (A.outerChartFrameAt a k) y h = frameProjectionCLM (A.center k)
      (cross a (fderiv ℝ (fun y ↦ (A.point k y : Space)) y h)) := by
  have h₁ : A.outerChartFrameAt a k = fun y ↦
      ((frameProjectionCLM (A.center k)).comp (cross a)) (A.point k y : Space) :=
    funext fun y ↦ A.frameAt_eq a k y
  have h₂ := (((frameProjectionCLM (A.center k)).comp (cross a)).hasFDerivAt.comp y
    (A.point_differentiableAt hy).hasFDerivAt).fderiv
  rw [h₁]
  exact DFunLike.congr_fun h₂ h

private theorem half_sum_component {k : K} {y : ℝ × ℝ} (hy : y ∈ A.disk k) (i n : Fin 3)
    (h : ℝ × ℝ) :
    1 / 2 * ∑ a, sphereFrame (A.center k) (cross a (A.point k y : Space)) i *
      sphereFrame (A.center k) (cross a (fderiv ℝ (fun y ↦ (A.point k y : Space)) y h)) n =
    -(sphereFrame (A.center k) (A.point k y : Space) n *
      sphereFrame (A.center k) (fderiv ℝ (fun y ↦ (A.point k y : Space)) y h) i) := by
  rw [half_sum_frame_cross, A.point_orthogonal hy, zero_mul, zero_sub]

/-- The half sum of the derivatives of the rotation fields along themselves in the
projection chart of the sphere of radius `J`, over the chart disk. -/
theorem half_sum_fderiv_outerChartFrameAt {k : K} {y : ℝ × ℝ} (hy : y ∈ A.disk k) :
    (1 / 2 : ℝ) • ∑ a, fderiv ℝ (A.outerChartFrameAt a k) y (A.outerChartFrameAt a k y) =
      (-(2 / A.radius (A.base k) ^ 2)) • y := by
  let R := sphereFrame (A.center k)
  let V := fderiv ℝ (fun y ↦ (A.point k y : Space)) y
  let J := A.radius (A.base k)
  have hs (h : ℝ × ℝ) : h = h.1 • ((1, 0) : ℝ × ℝ) + h.2 • ((0, 1) : ℝ × ℝ) := by
    ext <;> simp
  have hP (x : Space) : frameProjectionCLM (A.center k) x = (R x 0, R x 1) := by
    rw [frameProjectionCLM_apply]
    rfl
  have hv := A.projection_point hy
  have h₀ := A.projection_deriv hy (1, 0)
  have h₁ := A.projection_deriv hy (0, 1)
  rw [hP] at hv h₀ h₁
  have hv₀ : R (A.point k y : Space) 0 = J⁻¹ * y.1 := congrArg Prod.fst hv
  have hv₁ : R (A.point k y : Space) 1 = J⁻¹ * y.2 := congrArg Prod.snd hv
  have hx : R (V (1, 0)) 0 = J⁻¹ := (congrArg Prod.fst h₀).trans (mul_one _)
  have hy' : R (V (0, 1)) 1 = J⁻¹ := (congrArg Prod.snd h₁).trans (mul_one _)
  have key (n : Fin 3) : 1 / 2 * ∑ a, R (cross a (V (A.outerChartFrameAt a k y))) n =
      -(2 / J ^ 2) * (J * R (A.point k y : Space) n) := by
    have e (a : Plane) : R (cross a (V (A.outerChartFrameAt a k y))) n =
        R (cross a (A.point k y : Space)) 0 * R (cross a (V (1, 0))) n +
          R (cross a (A.point k y : Space)) 1 * R (cross a (V (0, 1))) n := by
      have e₁ : A.outerChartFrameAt a k y = (R (cross a (A.point k y : Space)) 0,
          R (cross a (A.point k y : Space)) 1) := by rw [A.frameAt_eq, hP]
      rw [e₁, hs (R (cross a (A.point k y : Space)) 0, R (cross a (A.point k y : Space)) 1)]
      simp only [map_add, map_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have h₂ := A.half_sum_component hy 0 n (1, 0)
    have h₃ := A.half_sum_component hy 1 n (0, 1)
    change _ = -(R _ n * R (V (1, 0)) 0) at h₂
    change _ = -(R _ n * R (V (0, 1)) 1) at h₃
    rw [hx] at h₂
    rw [hy'] at h₃
    have hJ : J ≠ 0 := (A.radius_pos _).ne'
    simp only [e, Finset.sum_add_distrib, mul_add]
    refine (congrArg₂ (· + ·) h₂ h₃).trans ?_
    field_simp
    ring
  have hJ : J ≠ 0 := (A.radius_pos _).ne'
  have hsum : ∑ a, fderiv ℝ (A.outerChartFrameAt a k) y (A.outerChartFrameAt a k y) =
      (∑ a, R (cross a (V (A.outerChartFrameAt a k y))) 0,
        ∑ a, R (cross a (V (A.outerChartFrameAt a k y))) 1) := by
    simp only [A.fderiv_frameAt _ hy, hP]
    refine Prod.ext ?_ ?_
    · exact Prod.fst_sum
    · exact Prod.snd_sum
  rw [hsum]
  refine Prod.ext ?_ ?_
  · refine (key 0).trans ?_
    rw [hv₀, mul_inv_cancel_left₀ hJ]
    rfl
  · refine (key 1).trans ?_
    rw [hv₁, mul_inv_cancel_left₀ hJ]
    rfl

end SeedTaperAtlas

end NLW
