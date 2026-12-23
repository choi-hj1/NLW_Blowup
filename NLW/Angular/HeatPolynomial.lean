module

public import NLW.Angular.LegendreODE
public import NLW.Angular.Moment
public import NLW.Angular.ZonalOperator

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Tactic.Ring

/-! # The spherical Laplacian on finite zonal polynomials -/

public section

open scoped BigOperators ContDiff

namespace NLW

/-- Evaluate the spherical Laplacian of the restriction of an ambient function
at a unit vector. The formula uses ambient derivatives. -/
@[expose] noncomputable def sphericalLaplaceAt (F : Space → ℝ) (x : Space) : ℝ :=
  Laplacian.laplacian F x - fderiv ℝ (fderiv ℝ F) x x x - 2 * fderiv ℝ F x x

private theorem sphericalLaplaceAt_eq_trace (F : Space → ℝ) (x : Space) :
    let e := EuclideanSpace.basisFun (Fin 3) ℝ
    sphericalLaplaceAt F x =
      (∑ i, iteratedFDeriv ℝ 2 F x ![e i, e i]) - iteratedFDeriv ℝ 2 F x ![x, x] -
        2 * fderiv ℝ F x x := by
  intro e
  rw [sphericalLaplaceAt, InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ e,
    iteratedFDeriv_two_apply F x ![x, x]]
  rfl

/-- The operator commutes with finite sums of functions that are `C²` at the evaluation point. -/
theorem sphericalLaplaceAt_finset_sum {ι : Type*} (T : Finset ι) {F : ι → Space → ℝ} {x : Space}
    (hF : ∀ i ∈ T, ContDiffAt ℝ 2 (F i) x) :
    sphericalLaplaceAt (fun y => ∑ i ∈ T, F i y) x =
      ∑ i ∈ T, sphericalLaplaceAt (F i) x := by
  have hd (i : ι) (hi : i ∈ T) : DifferentiableAt ℝ (F i) x :=
    (hF i hi).differentiableAt (by simp)
  simp only [sphericalLaplaceAt_eq_trace, iteratedFDeriv_fun_sum_apply hF, fderiv_fun_sum hd,
    sum_apply, Finset.sum_sub_distrib, Finset.mul_sum]
  rw [Finset.sum_comm]

/-- The operator commutes with multiplying a locally `C²` function by a constant. -/
theorem sphericalLaplaceAt_const_mul (a : ℝ) {F : Space → ℝ} {x : Space}
    (hF : ContDiffAt ℝ 2 F x) :
    sphericalLaplaceAt (fun y => a * F y) x = a * sphericalLaplaceAt F x := by
  have hsecond := iteratedFDeriv_const_smul_apply' (a := a) hF
  change iteratedFDeriv ℝ 2 (fun y => a * F y) x = a • iteratedFDeriv ℝ 2 F x at hsecond
  have hfirst : fderiv ℝ (fun y => a * F y) x = a • fderiv ℝ F x :=
    (((hF.differentiableAt (by simp)).hasFDerivAt).const_mul a).fderiv
  simp only [sphericalLaplaceAt_eq_trace, hsecond, hfirst, smul_apply, smul_eq_mul, ← Finset.mul_sum]
  ring

/-- For a unit axis, the ambient formula on a zonal function reduces to the
scalar Legendre differential operator. -/
theorem sphericalLaplaceAt_zonal {F : ℝ → ℝ} (hF : ContDiff ℝ 2 F)
    {u : Space} (hu : ‖u‖ = 1) (x : Space) :
    sphericalLaplaceAt (fun y : Space => F (inner ℝ u y)) x =
      (1 - inner ℝ u x ^ 2) * deriv (deriv F) (inner ℝ u x) -
        2 * inner ℝ u x * deriv F (inner ℝ u x) := by
  rw [sphericalLaplaceAt, laplacian_zonal hF, fderiv_fderiv_zonal hF,
    fderiv_zonal (hF.differentiable (by simp) (inner ℝ u x)), hu]
  simp only [one_pow, mul_one, smul_apply, innerSL_apply_apply, smul_eq_mul]
  ring

/-- A zonal Legendre mode is a spherical Laplacian eigenfunction. -/
theorem sphericalLaplaceAt_legendre (l : ℕ) {u : Space} (hu : ‖u‖ = 1) (x : Space) :
    sphericalLaplaceAt (fun y : Space => legendre l (inner ℝ u y)) x =
      -((l : ℝ) * ((l : ℝ) + 1)) * legendre l (inner ℝ u x) := by
  rw [sphericalLaplaceAt_zonal ((contDiff_legendre l).of_le (by simp)) hu]
  exact legendre_ode l (inner ℝ u x)

/-- On a finite zonal polynomial the spherical Laplacian multiplies each
coefficient by its negative spherical eigenvalue. -/
theorem sphericalLaplaceAt_zonalSum (L : ℕ) (a : ℕ → ℝ) {u : Space} (hu : ‖u‖ = 1)
    (x : Space) :
    sphericalLaplaceAt (fun y : Space => zonalSum L a (inner ℝ u y)) x =
      zonalSum L (fun l => -((l : ℝ) * ((l : ℝ) + 1)) * a l) (inner ℝ u x) := by
  have hs (l : ℕ) : ContDiffAt ℝ 2 (fun y : Space => legendre l (inner ℝ u y)) x :=
    ((contDiff_legendre l).comp (innerSL ℝ u).contDiff).contDiffAt.of_le (by simp)
  unfold zonalSum
  rw [sphericalLaplaceAt_finset_sum (Finset.range L)
    (F := fun l y => (2 * (l : ℝ) + 1) * a l * legendre l (inner ℝ u y))
    (fun l _ => contDiffAt_const.mul (hs l))]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [sphericalLaplaceAt_const_mul _ (hs l), sphericalLaplaceAt_legendre l hu]
  ring

end NLW
