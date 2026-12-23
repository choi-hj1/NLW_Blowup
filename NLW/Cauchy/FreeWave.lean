module

public import NLW.Statement
public import NLW.Cauchy.Kirchhoff
import NLW.Physical.Mixed
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith

/-! # Time differentiation and smooth free waves -/

public section

open InnerProductSpace
open scoped BigOperators ContDiff InnerProductSpace

namespace NLW

/-- The ordinary time derivative of a globally smooth spacetime field is jointly smooth. -/
theorem contDiff_time_derivative {w : ℝ → Space → ℝ}
    (hw : ContDiff ℝ ∞ (Function.uncurry w)) :
    ContDiff ℝ ∞ (Function.uncurry fun t x => deriv (w · x) t) := by
  apply contDiff_iff_contDiffAt.mpr
  rintro ⟨t, x⟩
  exact contDiffAt_time_deriv hw.contDiffAt

private noncomputable def directional (e : Space) (w : ℝ → Space → ℝ) (t : ℝ) (x : Space) : ℝ :=
  fderiv ℝ (w t) x e

private theorem contDiff_directional {w : ℝ → Space → ℝ}
    (hw : ContDiff ℝ ∞ (Function.uncurry w)) (e : Space) :
    ContDiff ℝ ∞ (Function.uncurry (directional e w)) := by
  have hg : ContDiff ℝ ∞ (fun z : ℝ × Space => gradient (w z.1) z.2) := by
    apply contDiff_iff_contDiffAt.mpr
    rintro ⟨t, x⟩
    exact contDiffAt_spatial_gradient hw.contDiffAt
  change ContDiff ℝ ∞ (fun z : ℝ × Space => fderiv ℝ (w z.1) z.2 e)
  simpa only [inner_gradient_left] using hg.inner ℝ contDiff_const

private theorem hasDerivAt_directional {w : ℝ → Space → ℝ}
    (hw : ContDiff ℝ ∞ (Function.uncurry w)) (e : Space) (t : ℝ) (x : Space) :
    HasDerivAt (fun s => directional e w s x)
      (directional e (fun s y => deriv (w · y) s) t x) t := by
  simpa only [inner_zero_right, zero_add, inner_gradient_left, directional] using
    (hasDerivAt_spatial_gradient (t := t) (x := x) hw.contDiffAt).inner ℝ (hasDerivAt_const t e)

private theorem hasDerivAt_directional_twice {w : ℝ → Space → ℝ}
    (hw : ContDiff ℝ ∞ (Function.uncurry w)) (e : Space) (t : ℝ) (x : Space) :
    HasDerivAt (fun s => directional e (directional e w) s x)
      (directional e (directional e (fun s y => deriv (w · y) s)) t x) t := by
  have heq : (fun s y => deriv (fun r => directional e w r y) s) =
      directional e (fun s y => deriv (w · y) s) :=
    funext fun s => funext fun y => (hasDerivAt_directional hw e s y).deriv
  have h := hasDerivAt_directional (contDiff_directional hw e) e t x
  rwa [heq] at h

private theorem laplacian_eq_sum_directional_twice {w : ℝ → Space → ℝ}
    (hw : ContDiff ℝ ∞ (Function.uncurry w)) (t : ℝ) (x : Space) :
    Laplacian.laplacian (w t) x =
      ∑ i : Fin 3, directional (EuclideanSpace.basisFun (Fin 3) ℝ i)
        (directional (EuclideanSpace.basisFun (Fin 3) ℝ i) w) t x := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  have hspace : ContDiff ℝ ∞ (w t) :=
    hw.comp (contDiff_const.prodMk contDiff_id)
  have hdf : ContDiffAt ℝ 1 (fderiv ℝ (w t)) x := hspace.contDiffAt.fderiv_right (by simp)
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis (w t) b]
  refine Finset.sum_congr rfl fun i _ => ?_
  let e := b i
  have he : fderiv ℝ (fun y => fderiv ℝ (w t) y e) x =
      (ContinuousLinearMap.apply ℝ ℝ e).comp (fderiv ℝ (fderiv ℝ (w t)) x) :=
    ((ContinuousLinearMap.apply ℝ ℝ e).hasFDerivAt.comp x
      (hdf.differentiableAt (by simp)).hasFDerivAt).fderiv
  change iteratedFDeriv ℝ (1 + 1) (w t) x ![e, e] = fderiv ℝ (fun y => fderiv ℝ (w t) y e) x e
  rw [iteratedFDeriv_succ_apply_right, iteratedFDeriv_one_apply, he]
  rfl

/-- On a smooth scalar field, the time derivative commutes with the spatial Laplacian. -/
theorem hasDerivAt_time_laplacian {w : ℝ → Space → ℝ}
    (hw : ContDiff ℝ ∞ (Function.uncurry w)) (t : ℝ) (x : Space) :
    HasDerivAt (fun s => Laplacian.laplacian (w s) x)
      (Laplacian.laplacian (fun y => deriv (w · y) t) x) t := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  let v := fun s y => deriv (w · y) s
  have hsum : HasDerivAt (fun s => ∑ i : Fin 3, directional (b i) (directional (b i) w) s x)
      (∑ i : Fin 3, directional (b i) (directional (b i) v) t x) t :=
    HasDerivAt.fun_sum (u := Finset.univ) fun i _ => hasDerivAt_directional_twice hw (b i) t x
  have heq : (fun s => Laplacian.laplacian (w s) x) =
      (fun s => ∑ i : Fin 3, directional (b i) (directional (b i) w) s x) :=
    funext fun s => laplacian_eq_sum_directional_twice hw s x
  rw [heq]
  change HasDerivAt _ (Laplacian.laplacian (v t) x) t
  rw [laplacian_eq_sum_directional_twice (contDiff_time_derivative hw) t x]
  exact hsum

/-- The time derivative of a smooth homogeneous wave is again a smooth homogeneous wave. -/
theorem time_derivative_wave_eq {w : ℝ → Space → ℝ}
    (hw : ContDiff ℝ ∞ (Function.uncurry w))
    (hwave : ∀ t x, deriv (deriv (w · x)) t - Laplacian.laplacian (w t) x = 0) :
    let v := fun s y => deriv (w · y) s
    ContDiff ℝ ∞ (Function.uncurry v) ∧
      ∀ t x, deriv (deriv (v · x)) t - Laplacian.laplacian (v t) x = 0 := by
  refine ⟨contDiff_time_derivative hw, fun t x => ?_⟩
  have heq : deriv (deriv (w · x)) = fun s => Laplacian.laplacian (w s) x :=
    funext fun s => sub_eq_zero.mp (hwave s x)
  change deriv (deriv (deriv (w · x))) t - Laplacian.laplacian (fun y => deriv (w · y) t) x = 0
  rw [heq, (hasDerivAt_time_laplacian hw t x).deriv, sub_self]

private theorem smooth_time_slice {w : ℝ → Space → ℝ}
    (hw : ContDiff ℝ ∞ (Function.uncurry w)) (x : Space) : ContDiff ℝ ∞ (w · x) :=
  hw.comp (contDiff_id.prodMk contDiff_const)

private theorem add_wave_eq {v w : ℝ → Space → ℝ}
    (hv : ContDiff ℝ ∞ (Function.uncurry v)) (hw : ContDiff ℝ ∞ (Function.uncurry w))
    (hvWave : ∀ t x, deriv (deriv (v · x)) t - Laplacian.laplacian (v t) x = 0)
    (hwWave : ∀ t x, deriv (deriv (w · x)) t - Laplacian.laplacian (w t) x = 0)
    (t : ℝ) (x : Space) :
    deriv (deriv (fun s => v s x + w s x)) t - Laplacian.laplacian (fun y => v t y + w t y) x = 0 := by
  have hvTime := smooth_time_slice hv x
  have hwTime := smooth_time_slice hw x
  have hvSpace : ContDiff ℝ ∞ (v t) := hv.comp (contDiff_const.prodMk contDiff_id)
  have hwSpace : ContDiff ℝ ∞ (w t) := hw.comp (contDiff_const.prodMk contDiff_id)
  have hfirst : deriv (fun s => v s x + w s x) = fun s => deriv (v · x) s + deriv (w · x) s :=
    funext fun s => deriv_fun_add ((hvTime.differentiable (by simp)) s)
      ((hwTime.differentiable (by simp)) s)
  have hvd := ((contDiff_infty_iff_deriv.mp hvTime).2.differentiable (by simp)) t
  have hwd := ((contDiff_infty_iff_deriv.mp hwTime).2.differentiable (by simp)) t
  have hlap : Laplacian.laplacian (fun y => v t y + w t y) x =
      Laplacian.laplacian (v t) x + Laplacian.laplacian (w t) x :=
    (hvSpace.contDiffAt.of_le (by simp)).laplacian_add (hwSpace.contDiffAt.of_le (by simp))
  rw [hfirst, deriv_fun_add hvd hwd, hlap]
  linarith only [hvWave t x, hwWave t x]

/-- The free wave with displacement `u₀` and velocity `u₁`, expressed using the
Kirchhoff solution with zero initial displacement. -/
@[expose] noncomputable def freeWave (u₀ u₁ : Space → ℝ) (t : ℝ) (x : Space) : ℝ :=
  deriv (fun s => kirchhoff u₀ s x) t + kirchhoff u₁ t x

/-- Kirchhoff's free wave is jointly smooth, solves the homogeneous wave equation,
and attains the two prescribed initial data. -/
theorem freeWave_smooth_wave_data {u₀ u₁ : Space → ℝ}
    (hu₀ : ContDiff ℝ ∞ u₀) (hu₁ : ContDiff ℝ ∞ u₁) :
    ContDiff ℝ ∞ (Function.uncurry (freeWave u₀ u₁)) ∧
    (∀ t x, deriv (deriv (freeWave u₀ u₁ · x)) t - Laplacian.laplacian (freeWave u₀ u₁ t) x = 0) ∧
    ∀ x, freeWave u₀ u₁ 0 x = u₀ x ∧ deriv (freeWave u₀ u₁ · x) 0 = u₁ x := by
  let v := fun t x => deriv (fun s => kirchhoff u₀ s x) t
  have hk₁ := contDiff_kirchhoff hu₁
  obtain ⟨hv, hvWave⟩ := time_derivative_wave_eq (contDiff_kirchhoff hu₀) (kirchhoff_wave_eq hu₀)
  have hv' : ContDiff ℝ ∞ (Function.uncurry v) := hv
  refine ⟨?_, add_wave_eq hv' hk₁ hvWave (kirchhoff_wave_eq hu₁), ?_⟩
  · change ContDiff ℝ ∞ (fun z : ℝ × Space => v z.1 z.2 + kirchhoff u₁ z.1 z.2)
    exact hv'.add hk₁
  · intro x
    constructor
    · rw [freeWave, (hasDerivAt_kirchhoff_zero hu₀ x).deriv, kirchhoff_zero, add_zero]
    · have hvzero : HasDerivAt (v · x) 0 0 := by
        have hd := ((smooth_time_slice hv' x).differentiable (by simp)) 0
        have he : deriv (v · x) 0 = 0 := deriv_deriv_kirchhoff_zero hu₀ x
        simpa only [he] using hd.hasDerivAt
      have hfree : HasDerivAt (freeWave u₀ u₁ · x) (u₁ x) 0 := by
        change HasDerivAt (fun s => v s x + kirchhoff u₁ s x) (u₁ x) 0
        simpa only [zero_add] using hvzero.fun_add (hasDerivAt_kirchhoff_zero hu₁ x)
      exact hfree.deriv

end NLW

end
