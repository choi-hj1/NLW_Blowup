module

public import NLW.Cauchy.Sphere
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Ring
import NLW.Cauchy.AngularAverage
import NLW.Cauchy.Dilation
import NLW.Cauchy.MeanDerivatives

/-! # Kirchhoff's formula for zero initial displacement in three dimensions -/

public section

open Function MeasureTheory Metric
open scoped BigOperators ContDiff

namespace NLW

/-- Kirchhoff's solution with zero initial displacement and initial velocity `f`. -/
@[expose] noncomputable def kirchhoff (f : Space → ℝ) (t : ℝ) (x : Space) : ℝ :=
  t * sphereMean f t x

/-- The Kirchhoff profile is jointly smooth for smooth initial velocity. -/
theorem contDiff_kirchhoff {f : Space → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (uncurry (kirchhoff f)) :=
  contDiff_fst.mul (contDiff_sphereMean hf)

/-- Kirchhoff's profile has zero initial displacement. -/
@[simp] theorem kirchhoff_zero (f : Space → ℝ) (x : Space) : kirchhoff f 0 x = 0 :=
  zero_mul _

private theorem deriv_kirchhoff {f : Space → ℝ} (hf : ContDiff ℝ ∞ f) (t : ℝ) (x : Space) :
    deriv (fun s => kirchhoff f s x) t =
      sphereMean f t x + t * deriv (fun s => sphereMean f s x) t := by
  have h := ((hasDerivAt_id' t).fun_mul
    (hasDerivAt_sphereMean_time hf t x).differentiableAt.hasDerivAt).deriv
  simpa only [kirchhoff, one_mul] using h

/-- The initial time derivative of Kirchhoff's profile is the specified velocity. -/
theorem hasDerivAt_kirchhoff_zero {f : Space → ℝ} (hf : ContDiff ℝ ∞ f) (x : Space) :
    HasDerivAt (fun t => kirchhoff f t x) (f x) 0 := by
  have h := (hasDerivAt_id' (0 : ℝ)).fun_mul (hasDerivAt_sphereMean_time hf 0 x)
  simpa only [kirchhoff, one_mul, zero_mul, add_zero, sphereMean_zero] using h

private theorem deriv_deriv_kirchhoff {f : Space → ℝ} (hf : ContDiff ℝ ∞ f)
    (t : ℝ) (x : Space) :
    deriv (deriv (fun s => kirchhoff f s x)) t =
      2 * deriv (fun s => sphereMean f s x) t +
        t * deriv (deriv (fun s => sphereMean f s x)) t := by
  have hm := (hasDerivAt_sphereMean_time hf t x).differentiableAt.hasDerivAt
  have hm' := (hasDerivAt_deriv_sphereMean_time hf t x).differentiableAt.hasDerivAt
  have hD := hm.fun_add ((hasDerivAt_id' t).fun_mul hm')
  rw [show deriv (fun s => kirchhoff f s x) =
    (fun s => sphereMean f s x + s * deriv (fun r => sphereMean f r x) s)
    from funext fun s => deriv_kirchhoff hf s x, hD.deriv]
  ring

/-- The initial acceleration vanishes by the evenness of the spherical mean. -/
theorem deriv_deriv_kirchhoff_zero {f : Space → ℝ} (hf : ContDiff ℝ ∞ f) (x : Space) :
    deriv (deriv (fun t => kirchhoff f t x)) 0 = 0 := by
  rw [deriv_deriv_kirchhoff hf, deriv_sphereMean_time_zero hf, mul_zero, zero_mul, zero_add]

private theorem laplacian_kirchhoff {f : Space → ℝ} (hf : ContDiff ℝ ∞ f)
    (t : ℝ) (x : Space) :
    Laplacian.laplacian (kirchhoff f t) x = t * sphereMean (Laplacian.laplacian f) t x := by
  have hs : ContDiff ℝ ∞ (sphereMean f t) :=
    (contDiff_sphereMean hf).comp (contDiff_const.prodMk contDiff_id)
  have h := InnerProductSpace.laplacian_smul t
    (hs.contDiffAt.of_le (show (2 : ℕ∞ω) ≤ ∞ by simp) :
      ContDiffAt ℝ 2 (sphereMean f t) x)
  change Laplacian.laplacian (kirchhoff f t) x = t * Laplacian.laplacian (sphereMean f t) x at h
  rw [h, laplacian_sphereMean hf]

/-- The spherical mean obeys the scaled radial wave equation. -/
theorem sphereMean_scaled_radial_eq {f : Space → ℝ} (hf : ContDiff ℝ ∞ f)
    (t : ℝ) (x : Space) :
    t ^ 2 * sphereMean (Laplacian.laplacian f) t x -
      t ^ 2 * deriv (deriv (fun s => sphereMean f s x)) t -
      2 * t * deriv (fun s => sphereMean f s x) t = 0 := by
  let g := fun y : Space => f (x + t • y)
  have hscale : ContDiff ℝ ∞ (fun y : Space => t • y) := contDiff_id.const_smul t
  have hg : ContDiff ℝ ∞ g := hf.comp (contDiff_const.add hscale)
  have hscaled (η : UnitSphere) :
      Laplacian.laplacian g (η : Space) -
        fderiv ℝ (fderiv ℝ g) (η : Space) (η : Space) (η : Space) -
        2 * fderiv ℝ g (η : Space) (η : Space) =
      t ^ 2 * Laplacian.laplacian f (x + t • (η : Space)) -
        t ^ 2 * fderiv ℝ (fderiv ℝ f) (x + t • (η : Space)) (η : Space) (η : Space) -
        (2 * t) * fderiv ℝ f (x + t • (η : Space)) (η : Space) := by
    obtain ⟨hfirst, hsecond, hlap⟩ := dilation_derivatives hf x t (η : Space)
    rw [hlap, hsecond, hfirst, mul_assoc]
  have hzero := integral_spherical_laplacian_eq_zero hg
  simp_rw [hscaled] at hzero
  let _ : CompactSpace UnitSphere := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space) 1)
  have hintegrable {F : UnitSphere → ℝ} (hF : Continuous F) : Integrable F sphereProb :=
    hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hD : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by simp)
  have hD' : Continuous (fderiv ℝ (fderiv ℝ f)) :=
    (hf.fderiv_right (m := ∞) (by simp)).continuous_fderiv (by simp)
  have hLap : Continuous (Laplacian.laplacian f) := by
    let e := EuclideanSpace.basisFun (Fin 3) ℝ
    rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f e]
    simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    exact continuous_finsetSum _ fun i _ =>
      (hD'.clm_apply continuous_const).clm_apply continuous_const
  have hsample : Continuous (fun η : UnitSphere => x + t • (η : Space)) :=
    continuous_const.add ((continuous_const_smul t).comp continuous_subtypeVal)
  have hL : Integrable (fun η : UnitSphere => Laplacian.laplacian f (x + t • (η : Space)))
      sphereProb := hintegrable (hLap.comp hsample)
  have hH : Integrable (fun η : UnitSphere =>
      fderiv ℝ (fderiv ℝ f) (x + t • (η : Space)) (η : Space) (η : Space)) sphereProb :=
    hintegrable (((hD'.comp hsample).clm_apply continuous_subtypeVal).clm_apply continuous_subtypeVal)
  have hR : Integrable (fun η : UnitSphere =>
      fderiv ℝ f (x + t • (η : Space)) (η : Space)) sphereProb :=
    hintegrable ((hD.comp hsample).clm_apply continuous_subtypeVal)
  rw [integral_sub ((hL.const_mul (t ^ 2)).sub' (hH.const_mul (t ^ 2))) (hR.const_mul (2 * t)),
    integral_sub (hL.const_mul (t ^ 2)) (hH.const_mul (t ^ 2))] at hzero
  simp only [integral_const_mul] at hzero
  rw [(hasDerivAt_sphereMean_time hf t x).deriv, (hasDerivAt_deriv_sphereMean_time hf t x).deriv,
    sphereMean]
  exact hzero

/-- Kirchhoff's three-dimensional profile solves the homogeneous wave equation,
including at time zero. -/
theorem kirchhoff_wave_eq {f : Space → ℝ} (hf : ContDiff ℝ ∞ f) (t : ℝ) (x : Space) :
    deriv (deriv (fun s => kirchhoff f s x)) t - Laplacian.laplacian (kirchhoff f t) x = 0 := by
  by_cases ht : t = 0
  · simp only [ht, deriv_deriv_kirchhoff_zero hf, laplacian_kirchhoff hf, zero_mul, sub_zero]
  · rw [deriv_deriv_kirchhoff hf, laplacian_kirchhoff hf]
    apply (mul_eq_zero.mp ?_).resolve_left ht
    calc
      _ = -(t ^ 2 * sphereMean (Laplacian.laplacian f) t x -
          t ^ 2 * deriv (deriv (fun s => sphereMean f s x)) t -
          2 * t * deriv (fun s => sphereMean f s x) t) := by ring
      _ = 0 := by rw [sphereMean_scaled_radial_eq hf, neg_zero]

end NLW
