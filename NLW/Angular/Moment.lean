module

public import NLW.Cauchy.Sphere
public import Mathlib.Analysis.InnerProductSpace.LinearMap
import NLW.Cauchy.AngularAverage
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.Ring

/-! Fréchet derivatives and spherical Laplacian averages of zonal functions. -/

public section

namespace NLW

open MeasureTheory
open scoped BigOperators ContDiff

/-- The Fréchet derivative of a zonal function is the projection onto its axis
scaled by the derivative of its scalar profile. -/
theorem fderiv_zonal {F : ℝ → ℝ} {u x : Space}
    (hF : DifferentiableAt ℝ F (inner ℝ u x)) :
    fderiv ℝ (fun y : Space => F (inner ℝ u y)) x =
      deriv F (inner ℝ u x) • innerSL ℝ u :=
  (hF.hasDerivAt.comp_hasFDerivAt x (innerSL ℝ u).hasFDerivAt).fderiv

/-- The second Fréchet derivative of a zonal function is the product of the two
directional projections scaled by the second derivative of the profile. -/
theorem fderiv_fderiv_zonal {F : ℝ → ℝ} (hF : ContDiff ℝ 2 F) (u x v w : Space) :
    fderiv ℝ (fderiv ℝ (fun y : Space => F (inner ℝ u y))) x v w =
      deriv (deriv F) (inner ℝ u x) * (inner ℝ u v * inner ℝ u w) := by
  have hfirst : fderiv ℝ (fun y : Space => F (inner ℝ u y)) =
      fun y => deriv F (inner ℝ u y) • innerSL ℝ u := by
    funext y
    exact fderiv_zonal (hF.differentiable (by simp) (inner ℝ u y))
  have hsecond : HasFDerivAt (fun y : Space => deriv F (inner ℝ u y))
      (deriv (deriv F) (inner ℝ u x) • innerSL ℝ u) x :=
    (hF.differentiable_deriv_two (inner ℝ u x)).hasDerivAt.comp_hasFDerivAt
      x (innerSL ℝ u).hasFDerivAt
  rw [hfirst, (hsecond.smul_const (innerSL ℝ u)).fderiv]
  simp only [ContinuousLinearMap.smulRight_apply, smul_apply,
    innerSL_apply_apply, smul_eq_mul, mul_assoc]

/-- The Euclidean Laplacian of a zonal function is the second derivative of
its profile multiplied by the squared norm of its axis. -/
theorem laplacian_zonal {F : ℝ → ℝ} (hF : ContDiff ℝ 2 F) (u x : Space) :
    Laplacian.laplacian (fun y : Space => F (inner ℝ u y)) x =
      deriv (deriv F) (inner ℝ u x) * ‖u‖ ^ 2 := by
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ e]
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    fderiv_fderiv_zonal hF, ← pow_two, ← Finset.mul_sum, e.sum_sq_inner_left]

/-- The spherical Laplacian of a smooth zonal profile about a unit axis has zero average. -/
theorem integral_zonal_laplacian_eq_zero {F : ℝ → ℝ} (hF : ContDiff ℝ ∞ F)
    (u : Space) (hu : ‖u‖ = 1) :
    (∫ w : UnitSphere, (1 - inner ℝ u (w : Space) ^ 2) *
      deriv (deriv F) (inner ℝ u (w : Space)) -
      2 * inner ℝ u (w : Space) * deriv F (inner ℝ u (w : Space)) ∂sphereProb) = 0 := by
  have hz : ContDiff ℝ ∞ (fun y : Space => F (inner ℝ u y)) :=
    hF.comp (innerSL ℝ u).contDiff
  have hF₂ : ContDiff ℝ 2 F := hF.of_le (by simp)
  refine (integral_congr_ae ?_).trans (integral_spherical_laplacian_eq_zero hz)
  filter_upwards [] with w
  rw [laplacian_zonal hF₂, fderiv_fderiv_zonal hF₂,
    fderiv_zonal (hF₂.differentiable (by simp) (inner ℝ u (w : Space))), hu]
  simp only [one_pow, mul_one, smul_apply, innerSL_apply_apply, smul_eq_mul]
  ring

end NLW

end
