module

public import NLW.Angular.HeatPolynomial
public import NLW.Angular.KernelRotation

import NLW.Cauchy.CompactIntegral
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Ring

/-! # Differentiating a zonal integral in its center -/

public section

open MeasureTheory
open scoped BigOperators ContDiff InnerProductSpace

namespace NLW

/-- The first derivative in the center differentiates the scalar kernel and
inserts the projection onto the direction of differentiation. -/
theorem fderiv_zonalIntegral_apply {k : ℝ → ℝ} {f : Space → ℝ}
    (hk : ContDiff ℝ ∞ k) (hf : Continuous f) (x v : Space) :
    fderiv ℝ (zonalIntegral k f) x v =
      ∫ w : UnitSphere, deriv k (inner ℝ x (w : Space)) *
        inner ℝ (w : Space) v * f (w : Space) ∂sphereProb := by
  let _ : CompactSpace UnitSphere := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space) 1)
  let F := fun y (w : UnitSphere) => k (inner ℝ (w : Space) y) * f (w : Space)
  let D := fun y (w : UnitSphere) =>
    (deriv k (inner ℝ (w : Space) y) * f (w : Space)) • innerSL ℝ (w : Space)
  have hw : Continuous (fun p : Space × UnitSphere => (p.2 : Space)) :=
    continuous_subtypeVal.comp continuous_snd
  have hinner := hw.inner continuous_fst (𝕜 := ℝ)
  have hdf : Continuous (deriv k) := hk.continuous_deriv (by simp)
  have hF : Continuous (Function.uncurry F) := (hk.continuous.comp hinner).mul (hf.comp hw)
  have hD : Continuous (Function.uncurry D) :=
    ((hdf.comp hinner).mul (hf.comp hw)).smul ((innerSL ℝ).continuous.comp hw)
  have hp (y : Space) (w : UnitSphere) : HasFDerivAt (F · w) (D y w) y := by
    have hd := ((hk.differentiable (by simp) (inner ℝ (w : Space) y)).hasDerivAt
      |>.comp_hasFDerivAt y (innerSL ℝ (w : Space)).hasFDerivAt).mul_const (f (w : Space))
    refine hd.congr_fderiv ?_
    dsimp only [D]
    rw [smul_smul, mul_comm]
  have hInt : Integrable (D x) sphereProb := (hD.uncurry_left x).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have heq : zonalIntegral k f = fun y => ∫ w : UnitSphere, F y w ∂sphereProb := by
    funext y
    unfold zonalIntegral
    congr 1
    funext w
    dsimp only [F]
    rw [real_inner_comm y (w : Space)]
  rw [heq, (hasFDerivAt_compact_integral (μ := sphereProb) hF hD hp x).fderiv,
    ContinuousLinearMap.integral_apply hInt]
  congr 1
  funext w
  change (deriv k (inner ℝ (w : Space) x) * f (w : Space)) * inner ℝ (w : Space) v = _
  rw [real_inner_comm (x : Space) (w : Space), mul_right_comm]

/-- The Hessian in the center differentiates the scalar kernel twice and
inserts the two directional projections. -/
theorem fderiv_fderiv_zonalIntegral_apply {k : ℝ → ℝ} {f : Space → ℝ}
    (hk : ContDiff ℝ ∞ k) (hf : ContDiff ℝ ∞ f) (x v d : Space) :
    fderiv ℝ (fderiv ℝ (zonalIntegral k f)) x v d =
      ∫ w : UnitSphere, deriv (deriv k) (inner ℝ x (w : Space)) *
        (inner ℝ (w : Space) v * inner ℝ (w : Space) d) * f (w : Space) ∂sphereProb := by
  let fv := fun w : Space => inner ℝ w d * f w
  have hf_v : Continuous fv :=
    (continuous_id.inner continuous_const (𝕜 := ℝ)).mul hf.continuous
  have hfirst : (fun y => fderiv ℝ (zonalIntegral k f) y d) = zonalIntegral (deriv k) fv := by
    funext y
    rw [fderiv_zonalIntegral_apply hk hf.continuous, zonalIntegral]
    congr 1
    funext w
    exact mul_assoc _ _ _
  have hfd := (contDiff_zonalIntegral hk hf).fderiv_right (m := ∞) (by simp)
  have hEval := ((ContinuousLinearMap.apply ℝ ℝ d).hasFDerivAt.comp x
    ((hfd.differentiable (by simp) x).hasFDerivAt)).fderiv
  have hEval' : fderiv ℝ (fun y => fderiv ℝ (zonalIntegral k f) y d) x v =
      fderiv ℝ (fderiv ℝ (zonalIntegral k f)) x v d :=
    congrArg (fun g : Space →L[ℝ] ℝ => g v) hEval
  rw [← hEval', hfirst, fderiv_zonalIntegral_apply (contDiff_infty_iff_deriv.mp hk).2 hf_v]
  congr 1
  funext w
  dsimp only [fv]
  ring

/-- The spherical Laplacian in the center of a zonal integral applies the
scalar Legendre differential operator to the kernel. -/
theorem sphericalLaplaceAt_zonalIntegral_kernel {k : ℝ → ℝ} {f : Space → ℝ}
    (hk : ContDiff ℝ ∞ k) (hf : ContDiff ℝ ∞ f) (x : Space) :
    sphericalLaplaceAt (zonalIntegral k f) x =
      zonalIntegral (fun t => (1 - t ^ 2) * deriv (deriv k) t - 2 * t * deriv k t) f x := by
  let _ : CompactSpace UnitSphere := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space) 1)
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  let P := fun w : UnitSphere => inner ℝ x (w : Space)
  let q := fun w : UnitSphere => f (w : Space)
  let d₁ := fun w : UnitSphere => deriv k (P w)
  let d₂ := fun w : UnitSphere => deriv (deriv k) (P w)
  have hP : Continuous P := (innerSL ℝ x).continuous.comp continuous_subtypeVal
  have hq : Continuous q := hf.continuous.comp continuous_subtypeVal
  have hd₁ : Continuous d₁ := (hk.continuous_deriv (by simp)).comp hP
  have hd₂ : Continuous d₂ :=
    ((contDiff_infty_iff_deriv.mp hk).2.continuous_deriv (by simp)).comp hP
  have hdir (v : Space) : Continuous (fun w : UnitSphere => inner ℝ (w : Space) v) :=
    continuous_subtypeVal.inner continuous_const (𝕜 := ℝ)
  have hInt₂ (v d : Space) : Integrable
      (fun w : UnitSphere => d₂ w * (inner ℝ (w : Space) v * inner ℝ (w : Space) d) * q w)
      sphereProb :=
    ((hd₂.mul ((hdir v).mul (hdir d))).mul hq).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hTrace : Laplacian.laplacian (zonalIntegral k f) x =
      ∫ w : UnitSphere, d₂ w * q w ∂sphereProb := by
    rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ e]
    simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      fderiv_fderiv_zonalIntegral_apply hk hf]
    change (∑ i, ∫ w : UnitSphere,
      d₂ w * (inner ℝ (w : Space) (e i) * inner ℝ (w : Space) (e i)) * q w ∂sphereProb) = _
    rw [← integral_finsetSum Finset.univ (fun i _ => hInt₂ (e i) (e i))]
    congr 1
    funext w
    calc
      _ = (d₂ w * q w) * (∑ i, inner ℝ (w : Space) (e i) ^ 2) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
      _ = _ := by
        rw [e.sum_sq_inner_left, mem_sphere_zero_iff_norm.mp w.property, one_pow, mul_one]
  have hIntTrace : Integrable (fun w => d₂ w * q w) sphereProb :=
    (hd₂.mul hq).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hInt₁ : Integrable
      (fun w : UnitSphere => d₁ w * inner ℝ (w : Space) x * q w) sphereProb :=
    ((hd₁.mul (hdir x)).mul hq).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [sphericalLaplaceAt, hTrace, fderiv_fderiv_zonalIntegral_apply hk hf,
    fderiv_zonalIntegral_apply hk hf.continuous]
  change (∫ w, d₂ w * q w ∂sphereProb) -
    (∫ w : UnitSphere, d₂ w * (inner ℝ (w : Space) x * inner ℝ (w : Space) x) * q w ∂sphereProb) -
    2 * (∫ w : UnitSphere, d₁ w * inner ℝ (w : Space) x * q w ∂sphereProb) = _
  have hRest : Integrable
      (fun w : UnitSphere => d₂ w * q w - d₂ w * (inner ℝ (w : Space) x * inner ℝ (w : Space) x) * q w)
      sphereProb := hIntTrace.sub (hInt₂ x x)
  rw [← integral_sub hIntTrace (hInt₂ x x), ← integral_const_mul,
    ← integral_sub hRest (hInt₁.const_mul 2)]
  unfold zonalIntegral
  congr 1
  funext w
  dsimp only [P, q, d₁, d₂]
  rw [real_inner_comm (x : Space) (w : Space)]
  ring

/-- A zonal integral with a Legendre kernel is a spherical Laplacian eigenfunction. -/
theorem sphericalLaplaceAt_zonalIntegral_legendre (l : ℕ) {f : Space → ℝ}
    (hf : ContDiff ℝ ∞ f) (x : Space) :
    sphericalLaplaceAt (zonalIntegral (legendre l) f) x =
      -((l : ℝ) * ((l : ℝ) + 1)) * zonalIntegral (legendre l) f x := by
  rw [sphericalLaplaceAt_zonalIntegral_kernel (contDiff_legendre l) hf]
  unfold zonalIntegral
  simp_rw [legendre_ode, mul_assoc, integral_const_mul]

end NLW
