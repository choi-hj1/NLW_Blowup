module

public import NLW.Angular.HeatPolynomial
public import NLW.Angular.KernelRotation

import NLW.Cauchy.AngularSum
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # The spherical Laplacian commutes with zonal integration -/

public section

open MeasureTheory
open scoped BigOperators ContDiff

namespace NLW

/-- On the unit sphere the spherical Laplacian is half the sum of the ordered
second rotation derivatives. -/
theorem two_mul_sphericalLaplaceAt_eq_sum_angularDerivative {f : Space → ℝ}
    (hf : ContDiff ℝ ∞ f) {x : Space} (hx : ‖x‖ = 1) :
    2 * sphericalLaplaceAt f x =
      ∑ i : Fin 3, ∑ j : Fin 3, angularDerivative i j (angularDerivative i j f) x := by
  have hsum := sum_angular_derivatives_eq f hf x hx
  change (∑ i : Fin 3, ∑ j : Fin 3, angularDerivative i j (angularDerivative i j f) x) = _ at hsum
  rw [hsum, sphericalLaplaceAt]
  ring

private theorem zonalIntegral_finset_sum {ι : Type*} (S : Finset ι) {k : ℝ → ℝ}
    {f : ι → Space → ℝ} (hk : Continuous k) (hf : ∀ i ∈ S, Continuous (f i)) (x : Space) :
    zonalIntegral k (fun y => ∑ i ∈ S, f i y) x = ∑ i ∈ S, zonalIntegral k (f i) x := by
  let _ : CompactSpace UnitSphere := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space) 1)
  have hK : Continuous (fun w : UnitSphere => k (inner ℝ x (w : Space))) :=
    hk.comp ((innerSL ℝ x).continuous.comp continuous_subtypeVal)
  unfold zonalIntegral
  simp only [Finset.mul_sum]
  exact integral_finsetSum S fun i hi =>
    (hK.mul ((hf i hi).comp continuous_subtypeVal)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

/-- For a smooth zonal kernel, the spherical Laplacian can act on the input
instead of on the integral as a function of its center. -/
theorem sphericalLaplaceAt_zonalIntegral {k : ℝ → ℝ} {f : Space → ℝ}
    (hk : ContDiff ℝ ∞ k) (hf : ContDiff ℝ ∞ f) {x : Space} (hx : ‖x‖ = 1) :
    sphericalLaplaceAt (zonalIntegral k f) x = zonalIntegral k (sphericalLaplaceAt f) x := by
  apply mul_left_cancel₀ (show (2 : ℝ) ≠ 0 by norm_num)
  rw [two_mul_sphericalLaplaceAt_eq_sum_angularDerivative (contDiff_zonalIntegral hk hf) hx]
  let g := fun i j : Fin 3 => angularDerivative i j (angularDerivative i j f)
  have hg (i j : Fin 3) : Continuous (g i j) :=
    (contDiff_angular_derivative (contDiff_angular_derivative hf i j) i j).continuous
  have hcommute (i j : Fin 3) :
      angularDerivative i j (angularDerivative i j (zonalIntegral k f)) x =
        zonalIntegral k (g i j) x := by
    rw [show angularDerivative i j (zonalIntegral k f) = zonalIntegral k (angularDerivative i j f)
      from funext (angularDerivative_zonalIntegral hk hf i j)]
    exact angularDerivative_zonalIntegral hk (contDiff_angular_derivative hf i j) i j x
  have hrow (i : Fin 3) : (∑ j, zonalIntegral k (g i j) x) =
      zonalIntegral k (fun y => ∑ j, g i j y) x :=
    (zonalIntegral_finset_sum Finset.univ hk.continuous (fun j _ => hg i j) x).symm
  simp_rw [hcommute, hrow]
  rw [← zonalIntegral_finset_sum Finset.univ hk.continuous
    (fun i _ => continuous_finsetSum _ (fun j _ => hg i j))]
  unfold zonalIntegral
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
  have hw : ‖(w : Space)‖ = 1 := mem_sphere_zero_iff_norm.mp w.property
  change k (inner ℝ x (w : Space)) * (∑ i, ∑ j, g i j (w : Space)) =
    2 * (k (inner ℝ x (w : Space)) * sphericalLaplaceAt f (w : Space))
  rw [← two_mul_sphericalLaplaceAt_eq_sum_angularDerivative hf hw]
  ring

end NLW
