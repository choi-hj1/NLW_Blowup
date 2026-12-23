module

public import NLW.Angular.TraceRotation
public import NLW.Angular.InverseEquation
public import NLW.Angular.ForwardSymbol

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The intrinsic heat equation and initial trace of the homogeneous adjustment -/

public section

open MeasureTheory Set
open scoped ContDiff

namespace NLW

/-- The intrinsic rotation derivative transfers from the homogeneous
heat adjustment to the datum. -/
theorem sphereAngularDerivative_angularHeatTraceAdjustment {r b a x : ℝ} {F : Space → ℝ}
    (hf : ContDiff ℝ ∞ F) (hb : 0 < b) (hx : a ≤ x) (i j : Fin 3) (y : UnitSphere) :
    sphereAngularDerivative i j (angularHeatTraceAdjustment r b a F x) y =
      angularHeatTraceAdjustment r b a (angularDerivative i j F) x y := by
  by_cases hij : i = j
  · subst j
    simp only [sphereAngularDerivative, ne_eq, not_true_eq_false, dite_false,
      angularHeatTraceAdjustment, heatSourceMode, zonalIntegral, angularDerivative,
      sub_self, map_zero, mul_zero, integral_zero, heatTraceMode, tsum_zero]
  · rw [sphereAngularDerivative, dite_eq_left hij]
    have hzero : sphereMap (rotPlane i j hij 0) y = y :=
      Subtype.ext (rot_plane_zero_apply i j hij (y : Space))
    simpa only [hzero] using (hasDerivAt_angularHeatTraceAdjustment_rotPlane hf hb hx i j hij y 0).deriv

private theorem sum_trace_source_second_rotation {F : Space → ℝ} (hf : ContDiff ℝ ∞ F)
    (y : UnitSphere) (l : ℕ) (a : ℝ) :
    (∑ p : Fin 3 × Fin 3, heatSourceMode
      (fun _ => angularDerivative p.1 p.2 (angularDerivative p.1 p.2 F)) y l a) =
      2 * heatSourceMode (fun _ => sphericalLaplaceAt F) y l a := by
  let _ : CompactSpace UnitSphere := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space) 1)
  let k (w : UnitSphere) := legendre l (inner ℝ (y : Space) (w : Space))
  let g (p : Fin 3 × Fin 3) (w : UnitSphere) :=
    angularDerivative p.1 p.2 (angularDerivative p.1 p.2 F) (w : Space)
  have hk : Continuous k := (contDiff_legendre l).continuous.comp
    ((innerSL ℝ (y : Space)).continuous.comp continuous_subtypeVal)
  have hg (p : Fin 3 × Fin 3) : Continuous (g p) :=
    (contDiff_angular_derivative (contDiff_angular_derivative hf p.1 p.2) p.1 p.2).continuous.comp
      continuous_subtypeVal
  have hint (p : Fin 3 × Fin 3) : Integrable (fun w => k w * g p w) sphereProb :=
    (hk.mul (hg p)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  change (∑ p : Fin 3 × Fin 3, (2 * (l : ℝ) + 1) * ∫ w, k w * g p w ∂sphereProb) =
    2 * ((2 * (l : ℝ) + 1) * ∫ w : UnitSphere, k w * sphericalLaplaceAt F (w : Space) ∂sphereProb)
  rw [← Finset.mul_sum, ← integral_finsetSum _ (fun p _ => hint p),
    mul_left_comm (2 : ℝ), ← integral_const_mul (2 : ℝ)]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
  change (∑ p, k w * g p w) = 2 * (k w * sphericalLaplaceAt F (w : Space))
  rw [← Finset.mul_sum, Fintype.sum_prod_type]
  change k w * (∑ i : Fin 3, ∑ j : Fin 3, angularDerivative i j (angularDerivative i j F)
    (w : Space)) = _
  rw [← two_mul_sphericalLaplaceAt_eq_sum_angularDerivative hf
    (mem_sphere_zero_iff_norm.mp w.property)]
  ring

/-- The intrinsic spherical Laplacian of the output is the homogeneous
heat adjustment of the ambient spherical Laplacian of the datum. -/
theorem sphereLaplacian_angularHeatTraceAdjustment {r b a x : ℝ} {F : Space → ℝ}
    (hf : ContDiff ℝ ∞ F) (hb : 0 < b) (hx : a ≤ x) (y : UnitSphere) :
    sphereLaplacian (angularHeatTraceAdjustment r b a F x) y =
      angularHeatTraceAdjustment r b a (sphericalLaplaceAt F) x y := by
  let g (p : Fin 3 × Fin 3) := angularDerivative p.1 p.2 (angularDerivative p.1 p.2 F)
  let v (p : Fin 3 × Fin 3) (l : ℕ) := heatTraceMode (zonalEigen r l) b a
    (heatSourceMode (fun _ => g p) y l a) x
  have hsecond (i j : Fin 3) :
      sphereAngularDerivative i j (sphereAngularDerivative i j
        (angularHeatTraceAdjustment r b a F x)) y =
      angularHeatTraceAdjustment r b a (g (i, j)) x y := by
    rw [funext (sphereAngularDerivative_angularHeatTraceAdjustment hf hb hx i j)]
    exact sphereAngularDerivative_angularHeatTraceAdjustment
      (contDiff_angular_derivative hf i j) hb hx i j y
  have hsum (p : Fin 3 × Fin 3) : Summable (v p) :=
    (angularHeatTraceAdjustment_summable
      (contDiff_angular_derivative (contDiff_angular_derivative hf p.1 p.2) p.1 p.2) hb hx y).1
  have hpoint (l : ℕ) : (∑ p, v p l) = 2 *
      heatTraceMode (zonalEigen r l) b a (heatSourceMode (fun _ => sphericalLaplaceAt F) y l a) x := by
    simp only [v, heatTraceMode, ← Finset.mul_sum]
    rw [show (∑ p : Fin 3 × Fin 3, heatSourceMode (fun _ => g p) y l a) =
      2 * heatSourceMode (fun _ => sphericalLaplaceAt F) y l a from
        sum_trace_source_second_rotation hf y l a]
    ring
  have htotal : (∑ p, ∑' l, v p l) =
      2 * angularHeatTraceAdjustment r b a (sphericalLaplaceAt F) x y := by
    rw [← Summable.tsum_finsetSum (fun p _ => hsum p)]
    change (∑' l, ∑ p, v p l) = _
    simp only [hpoint, tsum_mul_left, angularHeatTraceAdjustment]
  calc
    _ = (1 / 2 : ℝ) * (∑ p, ∑' l, v p l) := by
      simp only [sphereLaplacian, hsecond, Fintype.sum_prod_type, angularHeatTraceAdjustment, v]
    _ = _ := by rw [htotal]; ring

/-- The time derivative on the closed half-line equals the scaled intrinsic
spherical Laplacian of the homogeneous heat adjustment. -/
theorem hasDerivWithinAt_angularHeatTraceAdjustment_eq_sphereLaplacian
    {r b a x : ℝ} {F : Space → ℝ}
    (hf : ContDiff ℝ ∞ F) (hb : 0 < b) (hx : a ≤ x) (y : UnitSphere) :
    HasDerivWithinAt (fun t => angularHeatTraceAdjustment r b a F t y)
      (r ^ 2 * sphereLaplacian (angularHeatTraceAdjustment r b a F x) y) (Ici a) x := by
  rw [sphereLaplacian_angularHeatTraceAdjustment hf hb hx y]
  exact angularHeatTraceAdjustment_solves_on_Ici hf hb hx y

theorem hasDerivAt_angularHeatTraceAdjustment_eq_sphereLaplacian
    {r b a x : ℝ} {F : Space → ℝ}
    (hf : ContDiff ℝ ∞ F) (hb : 0 < b) (hx : a < x) (y : UnitSphere) :
    HasDerivAt (fun t => angularHeatTraceAdjustment r b a F t y)
      (r ^ 2 * sphereLaplacian (angularHeatTraceAdjustment r b a F x) y) x :=
  (hasDerivWithinAt_angularHeatTraceAdjustment_eq_sphereLaplacian hf hb hx.le y).hasDerivAt
    (Ici_mem_nhds hx)

/-- At the base time, the scaled intrinsic spherical Laplacian recovers the
datum after removing the finite low cutoff. -/
theorem four_mul_zonalScale_sq_sphereLaplacian_angularHeatTraceAdjustment_initial
    {r b a : ℝ} {F : Space → ℝ} {L : ℕ}
    (hf : ContDiff ℝ ∞ F) (hb : 0 < b) (hr : 0 < r)
    (hL : 2 ≤ (L : ℝ) * (Real.sqrt b * r)) (y : UnitSphere) :
    4 * r ^ 2 * sphereLaplacian (angularHeatTraceAdjustment r b a F a) y = F (y : Space) -
      zonalIntegral (zonalSum L (fun l => spectralCutoff (zonalEigen (Real.sqrt b * r) l)))
        F (y : Space) := by
  have hs := hasSum_forward_heatSourceMode_diagonal (f := fun _ => F) (t := a)
    hf (mul_pos (Real.sqrt_pos.mpr hb) hr) hL y
  have hlow : zonalLowHeat L (Real.sqrt b * r) 0 (fun z : UnitSphere => F (z : Space)) y =
      zonalIntegral (zonalSum L (fun l => spectralCutoff (zonalEigen (Real.sqrt b * r) l)))
        F (y : Space) := by
    simp only [zonalLowHeat, zonalApply_eq_zonalIntegral, mul_zero, Real.exp_zero, one_mul]
  have hdiff := (hasDerivWithinAt_angularHeatTraceAdjustment_eq_sphereLaplacian
    (r := r) (a := a) hf hb le_rfl y).derivWithin (uniqueDiffOn_Ici a a self_mem_Ici)
  have htime := (hasDerivWithinAt_angularHeatTraceAdjustment
    (r := r) (a := a) hf hb le_rfl y).derivWithin (uniqueDiffOn_Ici a a self_mem_Ici)
  simp only [sub_self, mul_zero, Real.exp_zero, one_mul, ← zonalEigen_sqrt_mul hb.le,
    hs.tsum_eq, hlow] at htime
  rw [mul_assoc, ← hdiff, htime]
  ring

/-- The physical radius and cutoff parameters give the trace coefficient
`J⁻²` and the low-pass scale `D₁/(2J)`. -/
theorem inv_sq_mul_sphereLaplacian_angularHeatTraceAdjustment_initial
    {J D₁ a : ℝ} {F : Space → ℝ} {L : ℕ}
    (hf : ContDiff ℝ ∞ F) (hJ : 0 < J) (hD₁ : 0 < D₁)
    (hL : 2 ≤ (L : ℝ) * (D₁ / (2 * J))) (y : UnitSphere) :
    (J ^ 2)⁻¹ * sphereLaplacian
      (angularHeatTraceAdjustment (1 / (2 * J)) (D₁ ^ 2) a F a) y = F (y : Space) -
      zonalIntegral (zonalSum L (fun l => spectralCutoff (zonalEigen (D₁ / (2 * J)) l)))
        F (y : Space) := by
  have hscale : Real.sqrt (D₁ ^ 2) * (1 / (2 * J)) = D₁ / (2 * J) := by
    rw [Real.sqrt_sq hD₁.le, mul_one_div]
  have hcoef : 4 * (1 / (2 * J)) ^ 2 = (J ^ 2)⁻¹ := by ring
  have h := four_mul_zonalScale_sq_sphereLaplacian_angularHeatTraceAdjustment_initial
    (b := D₁ ^ 2) (r := 1 / (2 * J)) (a := a) hf (by positivity) (by positivity)
    (hscale ▸ hL) y
  simpa only [hscale, hcoef] using h

end NLW
