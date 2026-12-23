module

public import NLW.Statement
public import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.Ring

/-! # Spatial divergence of the weighted wave flux -/

public section

open scoped BigOperators ContDiff InnerProductSpace

namespace NLW

/-- Coordinate products of directional derivatives recover the inner product of gradients. -/
theorem sum_directional_deriv_mul_eq_inner_gradient (f g : Space → ℝ) (x : Space) :
    (∑ i : Fin 3, fderiv ℝ f x (EuclideanSpace.basisFun (Fin 3) ℝ i) *
      fderiv ℝ g x (EuclideanSpace.basisFun (Fin 3) ℝ i)) =
      ⟪gradient f x, gradient g x⟫_ℝ := by
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  rw [← e.sum_inner_mul_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← toDual_gradient (f := f), ← toDual_gradient (f := g)]
  simp only [InnerProductSpace.toDual_apply_apply]
  rw [real_inner_comm (gradient g x) (e i)]

/-- The squared norm of a spatial gradient is the sum of the squared directional derivatives. -/
theorem norm_gradient_sq_eq_sum_directional_deriv_sq (f : Space → ℝ) (x : Space) :
    ‖gradient f x‖ ^ 2 =
      ∑ i : Fin 3, (fderiv ℝ f x (EuclideanSpace.basisFun (Fin 3) ℝ i)) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq]
  simpa only [pow_two] using (sum_directional_deriv_mul_eq_inner_gradient f f x).symm

/-- Pointwise divergence of the weighted wave flux with spatial components
given by the product of the weight, the velocity, and the corresponding
directional derivative of the position. -/
theorem divergence_weighted_wave_flux {w v u : Space → ℝ} {x : Space}
    (hw : ContDiffAt ℝ ∞ w x) (hv : ContDiffAt ℝ ∞ v x) (hu : ContDiffAt ℝ ∞ u x) :
    (∑ i : Fin 3, fderiv ℝ
      (fun y => w y * v y * fderiv ℝ u y (EuclideanSpace.basisFun (Fin 3) ℝ i))
      x (EuclideanSpace.basisFun (Fin 3) ℝ i)) =
    v x * ⟪gradient w x, gradient u x⟫_ℝ + w x * ⟪gradient v x, gradient u x⟫_ℝ +
      w x * v x * Laplacian.laplacian u x := by
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  have hw' := hw.differentiableAt (by simp)
  have hv' := hv.differentiableAt (by simp)
  have hu' : DifferentiableAt ℝ (fderiv ℝ u) x :=
    (hu.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero
  have hpoint (i : Fin 3) :
      fderiv ℝ (fun y => w y * v y * fderiv ℝ u y (e i)) x (e i) =
        v x * (fderiv ℝ w x (e i) * fderiv ℝ u x (e i)) +
          w x * (fderiv ℝ v x (e i) * fderiv ℝ u x (e i)) +
          w x * v x * iteratedFDeriv ℝ 2 u x ![e i, e i] := by
    have hconstant : DifferentiableAt ℝ (fun _ : Space => e i) x :=
      differentiableAt_const _
    have hprod := fderiv_fun_mul (hw'.mul hv') (hu'.clm_apply hconstant)
    simp only [Pi.mul_apply] at hprod
    rw [hprod, fderiv_mul hw' hv', fderiv_clm_apply hu' hconstant, iteratedFDeriv_two_apply]
    simp only [fderiv_fun_const, ContinuousLinearMap.comp_zero, zero_add, smul_add,
      add_apply, smul_apply, ContinuousLinearMap.flip_apply, smul_eq_mul, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  have hlap : Laplacian.laplacian u x =
      ∑ i : Fin 3, iteratedFDeriv ℝ 2 u x ![e i, e i] :=
    congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis u e) x
  calc
    _ = ∑ i : Fin 3, (v x * (fderiv ℝ w x (e i) * fderiv ℝ u x (e i)) +
        w x * (fderiv ℝ v x (e i) * fderiv ℝ u x (e i)) +
        w x * v x * iteratedFDeriv ℝ 2 u x ![e i, e i]) :=
      Finset.sum_congr rfl fun i _ => hpoint i
    _ = _ := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [sum_directional_deriv_mul_eq_inner_gradient w u x,
        sum_directional_deriv_mul_eq_inner_gradient v u x, ← hlap]

end NLW
