module

public import NLW.Acoustic.OuterChartDataMetric
public import NLW.Acoustic.OuterChartDataSeed
public import NLW.Acoustic.OuterChartDataLocal
public import NLW.Acoustic.OuterChartDataActual
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # The flat residual in a chart and the residual of the model equation on the sphere

Section 3.3, (3.16) and (3.24), and Section 4.3. In a projection chart with translated angles the
residual of the flat equation is the residual of the model equation on the sphere of radius `J` plus
`J⁻² / (2 ε²)` times an explicit operator of second order. The translation of the time angles is
contained in the chart coordinates.
-/

public section

noncomputable section

open Set Filter
open scoped Topology ContDiff

namespace NLW

local notation "Lift" => (ℝ × (ℝ × ℝ)) × (ℝ × ℝ)

/-- The change of the order of the coordinates as a linear equivalence. -/
private def liftEquiv : OuterChartPoint ≃L[ℝ] Lift :=
  (ContinuousLinearEquiv.prodAssoc ℝ ℝ (ℝ × ℝ) (ℝ × ℝ)).symm

private theorem liftEquiv_apply (q : OuterChartPoint) :
    liftEquiv q = outerChartLiftPoint q := rfl

/-- Derivatives of a function of the layer coordinates in the order of the outgoing
charts. No regularity is needed. -/
theorem outerChart_fderiv_lift (g : Lift → ℝ) (q d : OuterChartPoint) :
    fderiv ℝ (fun q ↦ g (outerChartLiftPoint q)) q d =
      fderiv ℝ g (outerChartLiftPoint q) (outerChartLiftPoint d) := by
  have h : fderiv ℝ (g ∘ liftEquiv) q =
      (fderiv ℝ g (liftEquiv q)).comp (liftEquiv : OuterChartPoint →L[ℝ] Lift) :=
    liftEquiv.comp_right_fderiv
  exact DFunLike.congr_fun h d

theorem contDiff_outerChartLiftPoint : ContDiff ℝ ∞ outerChartLiftPoint := liftEquiv.contDiff

variable {ι K : Type*} {S : SeedTaperAtlas ι K} {N Λ : ℕ}

/-- The flat directions of the outgoing charts in the layer coordinates. -/
theorem outerChartLiftPoint_flat (hs : S.shear = (Λ : ℝ) / ((10 * N : ℕ) : ℝ)) (k : K)
    (v : Fin 2) : outerChartLiftPoint
      ((0, (outerChartActualFrame N Λ).Y (S.eps (S.base k)) v) : OuterChartPoint) =
        outerChartFlatDir (S.eps (S.base k)) S.shear v := by
  rw [hs]
  rfl

private theorem lift_time (ht : S.time = 10 * N) : outerChartLiftPoint
    ((0, (outerChartActualFrame N Λ).D) : OuterChartPoint) = seedTaperTimeDir S.time := by
  rw [ht]
  rfl

/-- Section 3.3, (3.16) and (3.24). For a function `G` in the charts of the sphere of radius `J`,
smooth near a point over the chart disk, the residual of the flat equation in the outgoing chart is
the residual of the model equation on the sphere plus `J⁻² / (2 ε²)` times `outerChartMetricRest G`.
The numerators of the time and the angular frequencies are those of the angular construction. -/
theorem outerChart_flatResidual_lift (ht : S.time = 10 * N)
    (hs : S.shear = (Λ : ℝ) / ((10 * N : ℕ) : ℝ)) (L : ι → ℝ) {G : K → Lift → ℝ} {k : K}
    {q : OuterChartPoint} (hq : q.2.1 ∈ S.disk k)
    (hG : ContDiffAt ℝ ∞ (G k) (outerChartLiftPoint q)) :
    OuterProfile.flatResidual (outerChartActualFrame N Λ) (S.eps (S.base k)) (L (S.base k))
        (fun q ↦ G k (outerChartLiftPoint q)) q =
      S.model L G k (outerChartLiftPoint q) + (S.radius (S.base k) ^ 2)⁻¹ *
        S.outerChartMetricRest G k (outerChartLiftPoint q) / (2 * S.eps (S.base k) ^ 2) := by
  let R : Lift → ℝ := fun p ↦ 2 * fderiv ℝ (G k) p seedTaperNull
  have hR : OuterProfile.radialVelocity (fun q ↦ G k (outerChartLiftPoint q)) =
      fun q ↦ R (outerChartLiftPoint q) :=
    funext fun q ↦ congrArg (2 * ·) (outerChart_fderiv_lift (G k) q (1, 0))
  have hD (d : OuterChartPoint) : fderiv ℝ (OuterProfile.radialVelocity
      (fun q ↦ G k (outerChartLiftPoint q))) q d =
        fderiv ℝ R (outerChartLiftPoint q) (outerChartLiftPoint d) := by
    rw [hR, outerChart_fderiv_lift]
  have hY (v : Fin 2) : graphSecond (fun q ↦ G k (outerChartLiftPoint q)) q
      (0, (outerChartActualFrame N Λ).Y (S.eps (S.base k)) v) =
        S.outerChartFlat v (S.outerChartFlat v G) k (outerChartLiftPoint q) := by
    have h₁ : (fun y ↦ fderiv ℝ (fun q ↦ G k (outerChartLiftPoint q)) y
        (0, (outerChartActualFrame N Λ).Y (S.eps (S.base k)) v)) =
          fun y ↦ S.outerChartFlat v G k (outerChartLiftPoint y) := by
      funext y
      rw [outerChart_fderiv_lift, outerChartLiftPoint_flat hs]
      rfl
    unfold graphSecond
    rw [h₁, outerChart_fderiv_lift, outerChartLiftPoint_flat hs]
    rfl
  have h₂ := SeedTaperAtlas.half_sum_rot_rot_eq_flat (A := S) hG
    (show (outerChartLiftPoint q).1.2 ∈ S.disk k from hq)
  have h₃ : S.model L G k (outerChartLiftPoint q) =
      fderiv ℝ R (outerChartLiftPoint q) (seedTaperTimeDir S.time) / S.eps (S.base k) +
        (q.1 - 1 / R (outerChartLiftPoint q)) *
          fderiv ℝ R (outerChartLiftPoint q) seedTaperNull +
        1 / (2 * S.eps (S.base k) ^ 2) *
          (1 / 2 * ∑ a, S.rot a (S.rot a G) k (outerChartLiftPoint q)) + 2 * L (S.base k) := rfl
  unfold OuterProfile.flatResidual flatGraphResidual
  rw [hY, hY, hD, hD, lift_time ht, h₃, h₂, hR]
  have h₄ : outerChartLiftPoint ((1, 0) : OuterChartPoint) = seedTaperNull := rfl
  rw [h₄]
  ring

end NLW
