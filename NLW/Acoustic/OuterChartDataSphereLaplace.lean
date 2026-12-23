module

public import NLW.Acoustic.OuterChartDataMetric
public import NLW.Acoustic.OuterChartDataLinear
public import NLW.Acoustic.SeedTaperPhysical
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # The Laplacian in the slow chart position of a function on the sphere

Section 3.3, (3.24), and (3.26). For a smooth function on space, restricted to the unit sphere and
read in a projection chart of the sphere of radius `J`, the flat Laplacian in the chart position is
`J⁻²` times the Laplacian on the unit sphere plus `J⁻²` times an explicit operator of second order.
-/

public section

noncomputable section

open Set Filter
open scoped Topology ContDiff

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Lift" => (ℝ × (ℝ × ℝ)) × (ℝ × ℝ)

/-- The unit vectors of the slow plane. -/
@[expose] def outerChartUnit (v : Fin 2) : ℝ × ℝ := if v = 0 then (1, 0) else (0, 1)

/-- The second derivative of a function of the slow position in two unit directions. -/
@[expose] def outerChartHess (h : ℝ × ℝ → ℝ) (u v : Fin 2) (y : ℝ × ℝ) : ℝ :=
  fderiv ℝ (fun y ↦ fderiv ℝ h y (outerChartUnit v)) y (outerChartUnit u)

/-- The operator which multiplies `J⁻²` in the difference between the flat Laplacian and the
Laplacian on the sphere. -/
@[expose] def outerChartPlaneRest (h : ℝ × ℝ → ℝ) (y : ℝ × ℝ) : ℝ :=
  y.1 ^ 2 * outerChartHess h 0 0 y +
    y.1 * y.2 * (outerChartHess h 0 1 y + outerChartHess h 1 0 y) +
    y.2 ^ 2 * outerChartHess h 1 1 y +
    2 * (y.1 * fderiv ℝ h y (outerChartUnit 0) + y.2 * fderiv ℝ h y (outerChartUnit 1))

theorem outerChartSlowLaplacian_eq_hess {h : ℝ × ℝ → ℝ} {y : ℝ × ℝ} (hh : ContDiffAt ℝ ∞ h y) :
    outerChartSlowLaplacian h y = outerChartHess h 0 0 y + outerChartHess h 1 1 y := by
  have hD : DifferentiableAt ℝ (fderiv ℝ h) y :=
    (hh.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have h₁ (v : Fin 2) : outerChartHess h v v y =
      fderiv ℝ (fderiv ℝ h) y (outerChartUnit v) (outerChartUnit v) :=
    DFunLike.congr_fun ((ContinuousLinearMap.apply ℝ ℝ (outerChartUnit v)).hasFDerivAt.comp y
      hD.hasFDerivAt).fderiv _
  rw [h₁, h₁]
  unfold outerChartSlowLaplacian
  rw [Fin.sum_univ_two]
  rfl

namespace SeedTaperAtlas

variable {ι K : Type*} (A : SeedTaperAtlas ι K)

theorem outerChart_point_smooth {u : Space → ℝ} (hu : ContDiff ℝ ∞ u) {k : K} {y : ℝ × ℝ}
    (hy : y ∈ A.disk k) : ContDiffAt ℝ ∞ (fun y ↦ u (A.point k y : Space)) y := by
  have h₁ : ContDiffAt ℝ ∞ (fun y ↦ (A.radius (A.base k))⁻¹ •
      frameChart (A.center k) (A.radius (A.base k)) y) y :=
    (contDiffAt_frameChart (A.center k) (A.mem_chartDisk hy)).const_smul _
  refine (hu.contDiffAt.comp y h₁).congr_of_eventuallyEq ?_
  filter_upwards [(A.disk_open k).mem_nhds hy] with z hz
  exact congrArg u (A.coe_point hz)

/-- The chart position of a point of the layer coordinates. -/
private def slow : Lift →L[ℝ] ℝ × ℝ :=
  (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp (ContinuousLinearMap.fst ℝ (ℝ × (ℝ × ℝ)) (ℝ × ℝ))

private theorem slow_dir (e s : ℝ) (v : Fin 2) :
    slow (outerChartFlatDir e s v) = e • outerChartUnit v := by
  fin_cases v <;> ext <;> simp [slow, outerChartFlatDir, outerChartUnit]

variable {A}

/-- The flat derivatives of a function of the chart position. -/
private theorem flat_slow {h : K → ℝ × ℝ → ℝ} {k : K} {p : Lift}
    (hh : DifferentiableAt ℝ (h k) p.1.2) (v : Fin 2) :
    A.outerChartFlat v (fun k p ↦ h k p.1.2) k p =
      A.eps (A.base k) * fderiv ℝ (h k) p.1.2 (outerChartUnit v) := by
  have h₁ := (HasFDerivAt.comp (g := h k) p (f := fun p : Lift ↦ p.1.2) hh.hasFDerivAt
    slow.hasFDerivAt).fderiv
  change fderiv ℝ (h k ∘ fun p : Lift ↦ p.1.2) p _ = _
  rw [h₁]
  change fderiv ℝ (h k) p.1.2 (slow (outerChartFlatDir _ _ v)) = _
  rw [slow_dir, map_smul, smul_eq_mul]

private theorem flat_flat_slow {h : K → ℝ × ℝ → ℝ} {k : K} {p : Lift}
    (hh : ∀ᶠ y in 𝓝 p.1.2, ContDiffAt ℝ ∞ (h k) y) (u v : Fin 2) :
    A.outerChartFlat u (A.outerChartFlat v fun k p ↦ h k p.1.2) k p =
      A.eps (A.base k) ^ 2 * outerChartHess (h k) u v p.1.2 := by
  have h₁ : A.outerChartFlat v (fun k p ↦ h k p.1.2) k =ᶠ[𝓝 p]
      fun p ↦ A.eps (A.base k) * fderiv ℝ (h k) p.1.2 (outerChartUnit v) := by
    filter_upwards [slow.continuous.continuousAt.eventually hh] with q hq
    exact flat_slow (hq.differentiableAt (by simp)) v
  have h₂ : DifferentiableAt ℝ (fun y ↦ fderiv ℝ (h k) y (outerChartUnit v)) p.1.2 :=
    ((hh.self_of_nhds.fderiv_right (m := ∞) (by simp)).clm_apply
      contDiffAt_const).differentiableAt (by simp)
  have h₃ := flat_slow (A := A) (h := fun k y ↦ fderiv ℝ (h k) y (outerChartUnit v)) (p := p) h₂ u
  have h₄ : DifferentiableAt ℝ (fun p : Lift ↦ fderiv ℝ (h k) p.1.2 (outerChartUnit v)) p :=
    DifferentiableAt.comp (g := fun y ↦ fderiv ℝ (h k) y (outerChartUnit v))
      (f := fun p : Lift ↦ p.1.2) p h₂ slow.differentiableAt
  unfold outerChartFlat at h₁ h₃ ⊢
  rw [h₁.fderiv_eq, fderiv_const_mul h₄]
  change A.eps (A.base k) * fderiv ℝ _ p _ = _
  rw [h₃]
  unfold outerChartHess
  ring

/-- Section 3.3, (3.24): over the chart disk, the flat Laplacian in the chart position of the
restriction of a smooth function to the sphere of radius `J`. The formula is exact.
-/
theorem outerChart_slowLaplacian_point {u : Space → ℝ} (hu : ContDiff ℝ ∞ u) {k : K}
    {y : ℝ × ℝ} (hy : y ∈ A.disk k) :
    outerChartSlowLaplacian (fun y ↦ u (A.point k y : Space)) y =
      (A.radius (A.base k) ^ 2)⁻¹ *
        (sphereLaplacian (fun v : UnitSphere ↦ u (v : Space)) (A.point k y) +
          outerChartPlaneRest (fun y ↦ u (A.point k y : Space)) y) := by
  let h : K → ℝ × ℝ → ℝ := fun k y ↦ u (A.point k y : Space)
  let G : ι → Angles × (ℝ × Space) → ℝ := fun _ z ↦ u z.2.2
  let p : Lift := ((0, y), 0)
  have hG : ContDiff ℝ ∞ (G (A.base k)) := hu.comp contDiff_snd.snd
  have hh : ∀ᶠ z in 𝓝 p.1.2, ContDiffAt ℝ ∞ (h k) z := by
    filter_upwards [(A.disk_open k).mem_nhds hy] with z hz
    exact A.outerChart_point_smooth hu hz
  have h₁ := half_sum_rot_rot_coverPull (A := A) (G := G) (k := k) (p := p) hy
    (Eventually.of_forall fun z ↦ hG.contDiffAt)
  have hF : A.coverPull G = fun k p ↦ h k p.1.2 := rfl
  have hs : ContDiffAt ℝ ∞ (fun p : Lift ↦ h k p.1.2) p :=
    ContDiffAt.comp (g := h k) p hh.self_of_nhds slow.contDiff.contDiffAt
  have h₂ := half_sum_rot_rot_eq_flat (A := A) (F := fun k p ↦ h k p.1.2) (k := k) (p := p) hs hy
  have h₃ : sphereLaplacian (fun v : UnitSphere ↦ u (v : Space)) (A.point k y) =
      sphericalLaplaceAt u (A.point k y : Space) :=
    seedTaper_sphereLaplacian_restrict (Eventually.of_forall fun x ↦ hu.contDiffAt)
  have hd : DifferentiableAt ℝ (h k) p.1.2 := hh.self_of_nhds.differentiableAt (by simp)
  have he := (A.eps_pos (A.base k)).ne'
  have hJ := (A.radius_pos (A.base k)).ne'
  rw [hF, h₂] at h₁
  unfold outerChartMetricRest at h₁
  rw [flat_flat_slow hh, flat_flat_slow hh, flat_flat_slow hh, flat_flat_slow hh, flat_slow hd,
    flat_slow hd] at h₁
  rw [outerChartSlowLaplacian_eq_hess hh.self_of_nhds, h₃]
  change A.eps (A.base k) ^ 2 * outerChartHess (h k) 0 0 y +
    A.eps (A.base k) ^ 2 * outerChartHess (h k) 1 1 y - (A.radius (A.base k) ^ 2)⁻¹ *
      (y.1 ^ 2 * (A.eps (A.base k) ^ 2 * outerChartHess (h k) 0 0 y) +
        y.1 * y.2 * (A.eps (A.base k) ^ 2 * outerChartHess (h k) 0 1 y +
          A.eps (A.base k) ^ 2 * outerChartHess (h k) 1 0 y) +
        y.2 ^ 2 * (A.eps (A.base k) ^ 2 * outerChartHess (h k) 1 1 y) +
        2 * A.eps (A.base k) * (y.1 * (A.eps (A.base k) * fderiv ℝ (h k) y (outerChartUnit 0)) +
          y.2 * (A.eps (A.base k) * fderiv ℝ (h k) y (outerChartUnit 1)))) =
    (A.eps (A.base k) / A.radius (A.base k)) ^ 2 *
      sphericalLaplaceAt u (A.point k y : Space) at h₁
  apply mul_left_cancel₀ (pow_ne_zero 2 he)
  change A.eps (A.base k) ^ 2 * (outerChartHess (h k) 0 0 y + outerChartHess (h k) 1 1 y) =
    A.eps (A.base k) ^ 2 * ((A.radius (A.base k) ^ 2)⁻¹ *
      (sphericalLaplaceAt u (A.point k y : Space) + outerChartPlaneRest (h k) y))
  unfold outerChartPlaneRest
  rw [div_pow, div_eq_mul_inv] at h₁
  linear_combination h₁

end SeedTaperAtlas

end NLW
